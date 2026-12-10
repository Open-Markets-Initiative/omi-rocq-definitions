From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Investors Exchange IexTp Gap Fill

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
      - a run counted by a field

    License: MIT No Attribution
  *)

Module IexEquitiesIexTpGapFillV126Request.

  Module GapFillRequestMessage.

    (** "The Gap Fill Request is sent to request the retransmission of a particular message, a group of messages, or a portion of the bytestream" *)
    Record t := {
      version : N;
      request_type : N;
      message_protocol_id : N;
      channel_id : N;
      session_id : N;
      request_range_count : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (version record < 256 ^ N.of_nat 1)%N /\
      (request_type record < 256 ^ N.of_nat 1)%N /\
      (message_protocol_id record < 256 ^ N.of_nat 2)%N /\
      (channel_id record < 256 ^ N.of_nat 4)%N /\
      (session_id record < 256 ^ N.of_nat 4)%N /\
      (request_range_count record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (version record) ++
      encode_uint 1 (request_type record) ++
      encode_uint_le 2 (message_protocol_id record) ++
      encode_uint_le 4 (channel_id record) ++
      encode_uint_le 4 (session_id record) ++
      encode_uint_le 4 (request_range_count record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (version_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (request_type_value, bytes) =>
              match decode_uint_le 2 bytes with
              | None => None
              | Some (message_protocol_id_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (channel_id_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (session_id_value, bytes) =>
                          match decode_uint_le 4 bytes with
                          | None => None
                          | Some (request_range_count_value, bytes) =>
                              Some ({| version := version_value; request_type := request_type_value; message_protocol_id := message_protocol_id_value; channel_id := channel_id_value; session_id := session_id_value; request_range_count := request_range_count_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 16.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 bound_5]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End GapFillRequestMessage.

  Module RequestRangeBlock.

    (** Request Range Block (Sequenced Messages): the run requested, inclusive of both numbers *)
    Record t := {
      first_message_sequence_number : N;
      last_message_sequence_number : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (first_message_sequence_number record < 256 ^ N.of_nat 8)%N /\
      (last_message_sequence_number record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (first_message_sequence_number record) ++
      encode_uint_le 8 (last_message_sequence_number record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (first_message_sequence_number_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (last_message_sequence_number_value, bytes) =>
              Some ({| first_message_sequence_number := first_message_sequence_number_value; last_message_sequence_number := last_message_sequence_number_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 16.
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

  End RequestRangeBlock.

End IexEquitiesIexTpGapFillV126Request.
