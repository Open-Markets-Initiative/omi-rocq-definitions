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

Module AthexOasisControlChannelV51Server.

  Module ServerMessageHeader.

    (** Two characters opening every control message sent by the server, naming the message *)
    Record t := {
      server_message_type : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (server_message_type record) = 2.

    Definition encode (record : t) : list byte :=
      encode_bytes 2 (server_message_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 2 bytes with
      | None => None
      | Some (server_message_type_value, bytes) =>
          Some ({| server_message_type := server_message_type_value |}, bytes)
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

  End ServerMessageHeader.

  Module ServerLoginMessage.

    (** Sent by the Iocp in reply to a client's 'CL' request *)
    Record t := {
      result : N;
      snum : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (result record < 256 ^ N.of_nat 2)%N /\
      (snum record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (result record) ++
      encode_uint_le 4 (snum record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (result_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (snum_value, bytes) =>
              Some ({| result := result_value; snum := snum_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 6.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End ServerLoginMessage.

  Module ServerCloseConnectionMessage.

    (** Sent by the Iocp in reply to a client's 'CC' request *)
    Record t := {
      result : N;
      snum : N;
      channel : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (result record < 256 ^ N.of_nat 2)%N /\
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (channel record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (result record) ++
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (channel record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (result_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (snum_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (channel_value, bytes) =>
                  Some ({| result := result_value; snum := snum_value; channel := channel_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 7.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ServerCloseConnectionMessage.

  Module ServerChannelStatusMessage.

    (** Sent by the Iocp in reply to a client's 'CS' request *)
    Record t := {
      result : N;
      snum : N;
      channel : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (result record < 256 ^ N.of_nat 2)%N /\
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (channel record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (result record) ++
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (channel record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (result_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (snum_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (channel_value, bytes) =>
                  Some ({| result := result_value; snum := snum_value; channel := channel_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 7.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ServerChannelStatusMessage.

  Module ServerTransmissionMessage.

    (** Sent by the Iocp in reply to a client's 'CT' request *)
    Record t := {
      result : N;
      snum : N;
      state : list byte;
      lstpacksent : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (result record < 256 ^ N.of_nat 2)%N /\
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (state record) = 1 /\
      (lstpacksent record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (result record) ++
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (state record) ++
      encode_uint_le 4 (lstpacksent record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (result_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (snum_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (state_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (lstpacksent_value, bytes) =>
                      Some ({| result := result_value; snum := snum_value; state := state_value; lstpacksent := lstpacksent_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 11.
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
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ServerTransmissionMessage.

  Module ServerRetransmissionMessage.

    (** Sent by the Iocp in reply to a client's 'CR' request *)
    Record t := {
      result : N;
      snum : N;
      state : list byte;
      rid : N;
      rrangeb : N;
      rrangee : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (result record < 256 ^ N.of_nat 2)%N /\
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (state record) = 1 /\
      (rid record < 256 ^ N.of_nat 4)%N /\
      (rrangeb record < 256 ^ N.of_nat 4)%N /\
      (rrangee record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (result record) ++
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (state record) ++
      encode_uint_le 4 (rid record) ++
      encode_uint_le 4 (rrangeb record) ++
      encode_uint_le 4 (rrangee record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (result_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (snum_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (state_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (rid_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (rrangeb_value, bytes) =>
                          match decode_uint_le 4 bytes with
                          | None => None
                          | Some (rrangee_value, bytes) =>
                              Some ({| result := result_value; snum := snum_value; state := state_value; rid := rid_value; rrangeb := rrangeb_value; rrangee := rrangee_value |}, bytes)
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
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 bound_5]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ServerRetransmissionMessage.

  Module ServerAuthenticationChallengeMessage.

    (** First message of the authentication phase, carrying the random number the client computes its password hash with *)
    Record t := {
      snum : N;
      randnum : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      (randnum record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_uint_le 4 (randnum record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (randnum_value, bytes) =>
              Some ({| snum := snum_value; randnum := randnum_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 8.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End ServerAuthenticationChallengeMessage.

  Module ServerGeneralErrorMessage.

    (** Sent by the Iocp when a systemic or transaction error occurs *)
    Record t := {
      snum : N;
      errortype : list byte;
      errorid : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (errortype record) = 1 /\
      (errorid record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (errortype record) ++
      encode_uint_le 2 (errorid record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (errortype_value, bytes) =>
              match decode_uint_le 2 bytes with
              | None => None
              | Some (errorid_value, bytes) =>
                  Some ({| snum := snum_value; errortype := errortype_value; errorid := errorid_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 7.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ServerGeneralErrorMessage.

  Module ServerGeneralNotificationMessage.

    (** Sent by the Iocp when a systemic or transaction notification occurs *)
    Record t := {
      snum : N;
      notiftype : list byte;
      notifid : N;
      retrid : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (snum record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (notiftype record) = 1 /\
      (notifid record < 256 ^ N.of_nat 2)%N /\
      (retrid record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (snum record) ++
      encode_bytes 1 (notiftype record) ++
      encode_uint_le 2 (notifid record) ++
      encode_uint_le 4 (retrid record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (snum_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (notiftype_value, bytes) =>
              match decode_uint_le 2 bytes with
              | None => None
              | Some (notifid_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (retrid_value, bytes) =>
                      Some ({| snum := snum_value; notiftype := notiftype_value; notifid := notifid_value; retrid := retrid_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 11.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ServerGeneralNotificationMessage.

End AthexOasisControlChannelV51Server.
