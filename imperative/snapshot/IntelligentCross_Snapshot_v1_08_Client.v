From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Imperative Execution Intelligent Cross Tcp Snapshot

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
      - a Reassemble rule

    License: MIT No Attribution
  *)

Module IntelligentCrossSnapshotV108Client.

  Module ClientPacketHeader.

    (** Header of a TCPOut message sent by the client *)
    Record t := {
      length_ : N;
      client_message_type : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (length_ record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (client_message_type record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (length_ record) ++
      encode_bytes 1 (client_message_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (length__value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (client_message_type_value, bytes) =>
              Some ({| length_ := length__value; client_message_type := client_message_type_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 3.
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

  End ClientPacketHeader.

  Module LoginMessage.

    (** The client must login to the server before it will receive data *)
    Record t := {
      user : list byte;
      pass : list byte;
      market_day_identifier : list byte;
      feed_identifier : list byte;
      login_sequence : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (user record) = 6 /\
      Datatypes.length (pass record) = 10 /\
      Datatypes.length (market_day_identifier record) = 9 /\
      Datatypes.length (feed_identifier record) = 1 /\
      Datatypes.length (login_sequence record) = 20.

    Definition encode (record : t) : list byte :=
      encode_bytes 6 (user record) ++
      encode_bytes 10 (pass record) ++
      encode_bytes 9 (market_day_identifier record) ++
      encode_bytes 1 (feed_identifier record) ++
      encode_bytes 20 (login_sequence record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 6 bytes with
      | None => None
      | Some (user_value, bytes) =>
          match decode_bytes 10 bytes with
          | None => None
          | Some (pass_value, bytes) =>
              match decode_bytes 9 bytes with
              | None => None
              | Some (market_day_identifier_value, bytes) =>
                  match decode_bytes 1 bytes with
                  | None => None
                  | Some (feed_identifier_value, bytes) =>
                      match decode_bytes 20 bytes with
                      | None => None
                      | Some (login_sequence_value, bytes) =>
                          Some ({| user := user_value; pass := pass_value; market_day_identifier := market_day_identifier_value; feed_identifier := feed_identifier_value; login_sequence := login_sequence_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 46.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 bound_4]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End LoginMessage.

End IntelligentCrossSnapshotV108Client.
