From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Athens Exchange Group Iocp Control Channel

    Generated from the binary model. Every record is a run of fields, and carries the two
    theorems the model's rules call for: an encoding is as wide as its fields say, and
    decoding what was encoded gives the record back and leaves the bytes after it alone.

    A field is a number of its width, a run of bytes kept as they are, or a record nested
    in it. A number's width bounds it, which the record's own bound predicate states, and
    the round trip asks for that predicate - a field is an N, so the bound is not in the
    type. Text and reserved runs are kept byte for byte, so what is decoded encodes back
    unchanged.

    Each record is a module of its own, so two messages may both have a price and a
    consumer may read either.

    What this definition does not state, and the model does:
      - the dispatch that chooses a message by its type

    License: MIT No Attribution
  *)

Module AthexOasisControlChannelV51Client.

  Module ClientMessageHeader.

    (** Two characters opening every control message sent by the client, naming the message *)
    Record t := {
      client_message_type : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (client_message_type record) = 2.

    Definition encode (record : t) : list byte :=
      encode_bytes 2 (client_message_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 2 bytes with
      | None => None
      | Some (client_message_type_value, bytes) =>
          Some ({| client_message_type := client_message_type_value |}, bytes)
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 2.
    Proof.
      intros record. unfold encode.
      rewrite !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      unfold decode, encode.
      rewrite decode_encode_bytes by exact bound.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ClientMessageHeader.

  Module ClientLoginMessage.

    (** Sent by a client to authenticate itself immediately after establishing its control channel and receiving the 'AC' message *)
    Record t := {
      snum : N;
      usernamehash : list byte;
      userpasswordhash : list byte;
      randomnum : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (usernamehash record) = 21 /\
      Datatypes.length (userpasswordhash record) = 21 /\
      (randomnum record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 21 (usernamehash record) ++
      encode_bytes 21 (userpasswordhash record) ++
      encode_uint_le 4 (randomnum record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 21 bytes with
          | None => None
          | Some (usernamehash_value, bytes) =>
              match decode_bytes 21 bytes with
              | None => None
              | Some (userpasswordhash_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (randomnum_value, bytes) =>
                      Some ({| snum := snum_value; usernamehash := usernamehash_value; userpasswordhash := userpasswordhash_value; randomnum := randomnum_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 50.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ClientLoginMessage.

  Module ClientCloseConnectionMessage.

    (** Sent by a client to terminate its control and/or data connection *)
    Record t := {
      snum : N;
      channel : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (channel record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (channel record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (channel_value, bytes) =>
              Some ({| snum := snum_value; channel := channel_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 5.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ClientCloseConnectionMessage.

  Module ClientChannelStatusMessage.

    (** Sent by a client to query the status of its control or data connection, also usable as a session keep alive *)
    Record t := {
      snum : N;
      channel : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (channel record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (channel record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (channel_value, bytes) =>
              Some ({| snum := snum_value; channel := channel_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 5.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ClientChannelStatusMessage.

  Module ClientTransmissionMessage.

    (** Sent by a client to begin or stop the dissemination of time-sensitive or relaxed data feed *)
    Record t := {
      snum : N;
      state : list byte;
      dtype : list byte;
      lstpacksent : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (state record) = 1 /\
      Datatypes.length (dtype record) = 1 /\
      (lstpacksent record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (state record) ++
      encode_bytes 1 (dtype record) ++
      encode_uint_le 4 (lstpacksent record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (state_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (dtype_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (lstpacksent_value, bytes) =>
                      Some ({| snum := snum_value; state := state_value; dtype := dtype_value; lstpacksent := lstpacksent_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 10.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ClientTransmissionMessage.

  Module ClientRetransmissionMessage.

    (** Sent by a client to begin, or to stop and purge, a retransmission *)
    Record t := {
      snum : N;
      state : list byte;
      rid : N;
      itype : list byte;
      rcateg : list byte;
      rrangeb : N;
      rrangee : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (state record) = 1 /\
      (rid record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (itype record) = 1 /\
      Datatypes.length (rcateg record) = 1 /\
      (rrangeb record < 256 ^ N.of_nat 4)%N /\
      (rrangee record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (state record) ++
      encode_uint_le 4 (rid record) ++
      encode_bytes 1 (itype record) ++
      encode_bytes 1 (rcateg record) ++
      encode_uint_le 4 (rrangeb record) ++
      encode_uint_le 4 (rrangee record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (state_value, bytes) =>
              match decode_uint_le 4 bytes with
              | None => None
              | Some (rid_value, bytes) =>
                  match decode_bytes 1 bytes with
                  | None => None
                  | Some (itype_value, bytes) =>
                      match decode_bytes 1 bytes with
                      | None => None
                      | Some (rcateg_value, bytes) =>
                          match decode_uint_le 4 bytes with
                          | None => None
                          | Some (rrangeb_value, bytes) =>
                              match decode_uint_le 4 bytes with
                              | None => None
                              | Some (rrangee_value, bytes) =>
                                  Some ({| snum := snum_value; state := state_value; rid := rid_value; itype := itype_value; rcateg := rcateg_value; rrangeb := rrangeb_value; rrangee := rrangee_value |}, bytes)
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 19.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 bound_6]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ClientRetransmissionMessage.

End AthexOasisControlChannelV51Client.
