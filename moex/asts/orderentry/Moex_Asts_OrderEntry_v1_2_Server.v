From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Moscow Exchange ASTS Order Entry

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
      - a run filling what frames it
      - a block whose stated length holds more than its fields

    License: MIT No Attribution
  *)

Module MoexAstsOrderEntryV12Server.

  Module SbeHeader.

    (** Message body length, message id, message scheme id and message scheme version *)
    Record t := {
      block_length : N;
      template_id : N;
      schema_id : N;
      version : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (block_length record < 256 ^ N.of_nat 2)%N /\
      (template_id record < 256 ^ N.of_nat 2)%N /\
      (schema_id record < 256 ^ N.of_nat 2)%N /\
      (version record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (block_length record) ++
      encode_uint_le 2 (template_id record) ++
      encode_uint_le 2 (schema_id record) ++
      encode_uint_le 2 (version record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (block_length_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (template_id_value, bytes) =>
              match decode_uint_le 2 bytes with
              | None => None
              | Some (schema_id_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (version_value, bytes) =>
                      Some ({| block_length := block_length_value; template_id := template_id_value; schema_id := schema_id_value; version := version_value |}, bytes)
                  end
              end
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
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SbeHeader.

  Module SequenceMessage.

    (** SequenceMessage *)
    Record t := {
      sending_time : N;
      next_seq_no_optional : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (next_seq_no_optional record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (next_seq_no_optional record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (next_seq_no_optional_value, bytes) =>
              Some ({| sending_time := sending_time_value; next_seq_no_optional := next_seq_no_optional_value |}, bytes)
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

  End SequenceMessage.

  Module RetransmissionMessage.

    (** RetransmissionMessage *)
    Record t := {
      sending_time : N;
      request_timestamp : N;
      next_seq_no : N;
      count : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (request_timestamp record < 256 ^ N.of_nat 8)%N /\
      (next_seq_no record < 256 ^ N.of_nat 8)%N /\
      (count record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (request_timestamp record) ++
      encode_uint_le 8 (next_seq_no record) ++
      encode_uint_le 4 (count record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (request_timestamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (next_seq_no_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (count_value, bytes) =>
                      Some ({| sending_time := sending_time_value; request_timestamp := request_timestamp_value; next_seq_no := next_seq_no_value; count := count_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 28.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End RetransmissionMessage.

  Module TerminateMessage.

    (** TerminateMessage *)
    Record t := {
      sending_time : N;
      termination_code : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (termination_code record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint 1 (termination_code record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (termination_code_value, bytes) =>
              Some ({| sending_time := sending_time_value; termination_code := termination_code_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 9.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End TerminateMessage.

  Module SessionRejectMessage.

    (** SessionRejectMessage *)
    Record t := {
      sending_time : N;
      cl_ord_id : N;
      ref_tag_id : N;
      session_reject_reason : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (ref_tag_id record < 256 ^ N.of_nat 4)%N /\
      (session_reject_reason record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 4 (ref_tag_id record) ++
      encode_uint 1 (session_reject_reason record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (cl_ord_id_value, bytes) =>
              match decode_uint_le 4 bytes with
              | None => None
              | Some (ref_tag_id_value, bytes) =>
                  match decode_uint 1 bytes with
                  | None => None
                  | Some (session_reject_reason_value, bytes) =>
                      Some ({| sending_time := sending_time_value; cl_ord_id := cl_ord_id_value; ref_tag_id := ref_tag_id_value; session_reject_reason := session_reject_reason_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 21.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SessionRejectMessage.

  Module EstablishmentAckMessage.

    (** EstablishmentAckMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      next_seq_no : N;
      keep_alive_interval : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      (next_seq_no record < 256 ^ N.of_nat 8)%N /\
      (keep_alive_interval record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_uint_le 8 (next_seq_no record) ++
      encode_uint_le 2 (keep_alive_interval record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (next_seq_no_value, bytes) =>
                      match decode_uint_le 2 bytes with
                      | None => None
                      | Some (keep_alive_interval_value, bytes) =>
                          Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; next_seq_no := next_seq_no_value; keep_alive_interval := keep_alive_interval_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 34.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 bound_4]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End EstablishmentAckMessage.

  Module EstablishmentRejectMessage.

    (** EstablishmentRejectMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      establishment_reject_code : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      (establishment_reject_code record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_uint_le 2 (establishment_reject_code record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (establishment_reject_code_value, bytes) =>
                      Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; establishment_reject_code := establishment_reject_code_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 26.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End EstablishmentRejectMessage.

  Module ChangePasswordAckMessage.

    (** ChangePasswordAckMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      password : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (password record) = 8.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_bytes 8 (password record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_bytes 8 bytes with
                  | None => None
                  | Some (password_value, bytes) =>
                      Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; password := password_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 32.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ChangePasswordAckMessage.

  Module ChangePasswordRejectMessage.

    (** ChangePasswordRejectMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      rej_reason : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      (rej_reason record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_uint_le 2 (rej_reason record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (rej_reason_value, bytes) =>
                      Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; rej_reason := rej_reason_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 26.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End ChangePasswordRejectMessage.

  Module BusinessMessageRejectMessage.

    (** BusinessMessageRejectMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      cl_ord_id : N;
      msg_seq_num : N;
      ord_rej_reason : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (msg_seq_num record < 256 ^ N.of_nat 4)%N /\
      (ord_rej_reason record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 4 (msg_seq_num record) ++
      encode_uint_le 2 (ord_rej_reason record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (cl_ord_id_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (msg_seq_num_value, bytes) =>
                          match decode_uint_le 2 bytes with
                          | None => None
                          | Some (ord_rej_reason_value, bytes) =>
                              Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; cl_ord_id := cl_ord_id_value; msg_seq_num := msg_seq_num_value; ord_rej_reason := ord_rej_reason_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 38.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End BusinessMessageRejectMessage.

  Module ExecutionReportMessage.

    (** ExecutionReportMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      cl_ord_id : N;
      effective_time : N;
      order_id : N;
      orig_order_id : N;
      md_entry_id : N;
      orig_cl_ord_id : N;
      trd_match_id : N;
      price : N;
      order_qty : N;
      max_floor : N;
      cash_order_qty : N;
      last_px : N;
      last_qty : N;
      leaves_qty : N;
      cxl_qty : N;
      pre_matched_cum_qty : N;
      msg_seq_num : N;
      ord_cancel_reason : N;
      exec_type : list byte;
      ord_status : N;
      stipulation_value : N;
      side : N;
      ord_type : list byte;
      max_price_levels : N;
      time_in_force : N;
      order_restriction : N;
      trade_thru_time : list byte;
      liquidity_type : list byte;
      last_liquidity_ind : N;
      account : list byte;
      secondary_cl_ord_id : list byte;
      client_code : list byte;
      board : list byte;
      symbol : list byte;
      broker_ref : list byte;
      compliance_id : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (effective_time record < 256 ^ N.of_nat 8)%N /\
      (order_id record < 256 ^ N.of_nat 8)%N /\
      (orig_order_id record < 256 ^ N.of_nat 8)%N /\
      (md_entry_id record < 256 ^ N.of_nat 8)%N /\
      (orig_cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (trd_match_id record < 256 ^ N.of_nat 8)%N /\
      (price record < 256 ^ N.of_nat 8)%N /\
      (order_qty record < 256 ^ N.of_nat 8)%N /\
      (max_floor record < 256 ^ N.of_nat 8)%N /\
      (cash_order_qty record < 256 ^ N.of_nat 8)%N /\
      (last_px record < 256 ^ N.of_nat 8)%N /\
      (last_qty record < 256 ^ N.of_nat 8)%N /\
      (leaves_qty record < 256 ^ N.of_nat 8)%N /\
      (cxl_qty record < 256 ^ N.of_nat 8)%N /\
      (pre_matched_cum_qty record < 256 ^ N.of_nat 8)%N /\
      (msg_seq_num record < 256 ^ N.of_nat 4)%N /\
      (ord_cancel_reason record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (exec_type record) = 1 /\
      (ord_status record < 256 ^ N.of_nat 1)%N /\
      (stipulation_value record < 256 ^ N.of_nat 1)%N /\
      (side record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (ord_type record) = 1 /\
      (max_price_levels record < 256 ^ N.of_nat 1)%N /\
      (time_in_force record < 256 ^ N.of_nat 1)%N /\
      (order_restriction record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (trade_thru_time record) = 1 /\
      Datatypes.length (liquidity_type record) = 1 /\
      (last_liquidity_ind record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (account record) = 12 /\
      Datatypes.length (secondary_cl_ord_id record) = 12 /\
      Datatypes.length (client_code record) = 12 /\
      Datatypes.length (board record) = 4 /\
      Datatypes.length (symbol record) = 12 /\
      Datatypes.length (broker_ref record) = 20 /\
      Datatypes.length (compliance_id record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 8 (effective_time record) ++
      encode_uint_le 8 (order_id record) ++
      encode_uint_le 8 (orig_order_id record) ++
      encode_uint_le 8 (md_entry_id record) ++
      encode_uint_le 8 (orig_cl_ord_id record) ++
      encode_uint_le 8 (trd_match_id record) ++
      encode_uint_le 8 (price record) ++
      encode_uint_le 8 (order_qty record) ++
      encode_uint_le 8 (max_floor record) ++
      encode_uint_le 8 (cash_order_qty record) ++
      encode_uint_le 8 (last_px record) ++
      encode_uint_le 8 (last_qty record) ++
      encode_uint_le 8 (leaves_qty record) ++
      encode_uint_le 8 (cxl_qty record) ++
      encode_uint_le 8 (pre_matched_cum_qty record) ++
      encode_uint_le 4 (msg_seq_num record) ++
      encode_uint 1 (ord_cancel_reason record) ++
      encode_bytes 1 (exec_type record) ++
      encode_uint 1 (ord_status record) ++
      encode_uint 1 (stipulation_value record) ++
      encode_uint 1 (side record) ++
      encode_bytes 1 (ord_type record) ++
      encode_uint 1 (max_price_levels record) ++
      encode_uint 1 (time_in_force record) ++
      encode_uint 1 (order_restriction record) ++
      encode_bytes 1 (trade_thru_time record) ++
      encode_bytes 1 (liquidity_type record) ++
      encode_uint 1 (last_liquidity_ind record) ++
      encode_bytes 12 (account record) ++
      encode_bytes 12 (secondary_cl_ord_id record) ++
      encode_bytes 12 (client_code record) ++
      encode_bytes 4 (board record) ++
      encode_bytes 12 (symbol record) ++
      encode_bytes 20 (broker_ref record) ++
      encode_bytes 1 (compliance_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (cl_ord_id_value, bytes) =>
                      match decode_uint_le 8 bytes with
                      | None => None
                      | Some (effective_time_value, bytes) =>
                          match decode_uint_le 8 bytes with
                          | None => None
                          | Some (order_id_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (orig_order_id_value, bytes) =>
                                  match decode_uint_le 8 bytes with
                                  | None => None
                                  | Some (md_entry_id_value, bytes) =>
                                      match decode_uint_le 8 bytes with
                                      | None => None
                                      | Some (orig_cl_ord_id_value, bytes) =>
                                          match decode_uint_le 8 bytes with
                                          | None => None
                                          | Some (trd_match_id_value, bytes) =>
                                              match decode_uint_le 8 bytes with
                                              | None => None
                                              | Some (price_value, bytes) =>
                                                  match decode_uint_le 8 bytes with
                                                  | None => None
                                                  | Some (order_qty_value, bytes) =>
                                                      match decode_uint_le 8 bytes with
                                                      | None => None
                                                      | Some (max_floor_value, bytes) =>
                                                          match decode_uint_le 8 bytes with
                                                          | None => None
                                                          | Some (cash_order_qty_value, bytes) =>
                                                              match decode_uint_le 8 bytes with
                                                              | None => None
                                                              | Some (last_px_value, bytes) =>
                                                                  match decode_uint_le 8 bytes with
                                                                  | None => None
                                                                  | Some (last_qty_value, bytes) =>
                                                                      match decode_uint_le 8 bytes with
                                                                      | None => None
                                                                      | Some (leaves_qty_value, bytes) =>
                                                                          match decode_uint_le 8 bytes with
                                                                          | None => None
                                                                          | Some (cxl_qty_value, bytes) =>
                                                                              match decode_uint_le 8 bytes with
                                                                              | None => None
                                                                              | Some (pre_matched_cum_qty_value, bytes) =>
                                                                                  match decode_uint_le 4 bytes with
                                                                                  | None => None
                                                                                  | Some (msg_seq_num_value, bytes) =>
                                                                                      match decode_uint 1 bytes with
                                                                                      | None => None
                                                                                      | Some (ord_cancel_reason_value, bytes) =>
                                                                                          match decode_bytes 1 bytes with
                                                                                          | None => None
                                                                                          | Some (exec_type_value, bytes) =>
                                                                                              match decode_uint 1 bytes with
                                                                                              | None => None
                                                                                              | Some (ord_status_value, bytes) =>
                                                                                                  match decode_uint 1 bytes with
                                                                                                  | None => None
                                                                                                  | Some (stipulation_value_value, bytes) =>
                                                                                                      match decode_uint 1 bytes with
                                                                                                      | None => None
                                                                                                      | Some (side_value, bytes) =>
                                                                                                          match decode_bytes 1 bytes with
                                                                                                          | None => None
                                                                                                          | Some (ord_type_value, bytes) =>
                                                                                                              match decode_uint 1 bytes with
                                                                                                              | None => None
                                                                                                              | Some (max_price_levels_value, bytes) =>
                                                                                                                  match decode_uint 1 bytes with
                                                                                                                  | None => None
                                                                                                                  | Some (time_in_force_value, bytes) =>
                                                                                                                      match decode_uint 1 bytes with
                                                                                                                      | None => None
                                                                                                                      | Some (order_restriction_value, bytes) =>
                                                                                                                          match decode_bytes 1 bytes with
                                                                                                                          | None => None
                                                                                                                          | Some (trade_thru_time_value, bytes) =>
                                                                                                                              match decode_bytes 1 bytes with
                                                                                                                              | None => None
                                                                                                                              | Some (liquidity_type_value, bytes) =>
                                                                                                                                  match decode_uint 1 bytes with
                                                                                                                                  | None => None
                                                                                                                                  | Some (last_liquidity_ind_value, bytes) =>
                                                                                                                                      match decode_bytes 12 bytes with
                                                                                                                                      | None => None
                                                                                                                                      | Some (account_value, bytes) =>
                                                                                                                                          match decode_bytes 12 bytes with
                                                                                                                                          | None => None
                                                                                                                                          | Some (secondary_cl_ord_id_value, bytes) =>
                                                                                                                                              match decode_bytes 12 bytes with
                                                                                                                                              | None => None
                                                                                                                                              | Some (client_code_value, bytes) =>
                                                                                                                                                  match decode_bytes 4 bytes with
                                                                                                                                                  | None => None
                                                                                                                                                  | Some (board_value, bytes) =>
                                                                                                                                                      match decode_bytes 12 bytes with
                                                                                                                                                      | None => None
                                                                                                                                                      | Some (symbol_value, bytes) =>
                                                                                                                                                          match decode_bytes 20 bytes with
                                                                                                                                                          | None => None
                                                                                                                                                          | Some (broker_ref_value, bytes) =>
                                                                                                                                                              match decode_bytes 1 bytes with
                                                                                                                                                              | None => None
                                                                                                                                                              | Some (compliance_id_value, bytes) =>
                                                                                                                                                                  Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; cl_ord_id := cl_ord_id_value; effective_time := effective_time_value; order_id := order_id_value; orig_order_id := orig_order_id_value; md_entry_id := md_entry_id_value; orig_cl_ord_id := orig_cl_ord_id_value; trd_match_id := trd_match_id_value; price := price_value; order_qty := order_qty_value; max_floor := max_floor_value; cash_order_qty := cash_order_qty_value; last_px := last_px_value; last_qty := last_qty_value; leaves_qty := leaves_qty_value; cxl_qty := cxl_qty_value; pre_matched_cum_qty := pre_matched_cum_qty_value; msg_seq_num := msg_seq_num_value; ord_cancel_reason := ord_cancel_reason_value; exec_type := exec_type_value; ord_status := ord_status_value; stipulation_value := stipulation_value_value; side := side_value; ord_type := ord_type_value; max_price_levels := max_price_levels_value; time_in_force := time_in_force_value; order_restriction := order_restriction_value; trade_thru_time := trade_thru_time_value; liquidity_type := liquidity_type_value; last_liquidity_ind := last_liquidity_ind_value; account := account_value; secondary_cl_ord_id := secondary_cl_ord_id_value; client_code := client_code_value; board := board_value; symbol := symbol_value; broker_ref := broker_ref_value; compliance_id := compliance_id_value |}, bytes)
                                                                                                                                                              end
                                                                                                                                                          end
                                                                                                                                                      end
                                                                                                                                                  end
                                                                                                                                              end
                                                                                                                                          end
                                                                                                                                      end
                                                                                                                                  end
                                                                                                                              end
                                                                                                                          end
                                                                                                                      end
                                                                                                                  end
                                                                                                              end
                                                                                                          end
                                                                                                      end
                                                                                                  end
                                                                                              end
                                                                                          end
                                                                                      end
                                                                                  end
                                                                              end
                                                                          end
                                                                      end
                                                                  end
                                                              end
                                                          end
                                                      end
                                                  end
                                              end
                                          end
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 241.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 [bound_17 [bound_18 [bound_19 [bound_20 [bound_21 [bound_22 [bound_23 [bound_24 [bound_25 [bound_26 [bound_27 [bound_28 [bound_29 [bound_30 [bound_31 [bound_32 [bound_33 [bound_34 [bound_35 [bound_36 [bound_37 bound_38]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint_le by exact bound_7.
      rewrite decode_encode_uint_le by exact bound_8.
      rewrite decode_encode_uint_le by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_uint_le by exact bound_11.
      rewrite decode_encode_uint_le by exact bound_12.
      rewrite decode_encode_uint_le by exact bound_13.
      rewrite decode_encode_uint_le by exact bound_14.
      rewrite decode_encode_uint_le by exact bound_15.
      rewrite decode_encode_uint_le by exact bound_16.
      rewrite decode_encode_uint_le by exact bound_17.
      rewrite decode_encode_uint_le by exact bound_18.
      rewrite decode_encode_uint_le by exact bound_19.
      rewrite decode_encode_uint by exact bound_20.
      rewrite decode_encode_bytes by exact bound_21.
      rewrite decode_encode_uint by exact bound_22.
      rewrite decode_encode_uint by exact bound_23.
      rewrite decode_encode_uint by exact bound_24.
      rewrite decode_encode_bytes by exact bound_25.
      rewrite decode_encode_uint by exact bound_26.
      rewrite decode_encode_uint by exact bound_27.
      rewrite decode_encode_uint by exact bound_28.
      rewrite decode_encode_bytes by exact bound_29.
      rewrite decode_encode_bytes by exact bound_30.
      rewrite decode_encode_uint by exact bound_31.
      rewrite decode_encode_bytes by exact bound_32.
      rewrite decode_encode_bytes by exact bound_33.
      rewrite decode_encode_bytes by exact bound_34.
      rewrite decode_encode_bytes by exact bound_35.
      rewrite decode_encode_bytes by exact bound_36.
      rewrite decode_encode_bytes by exact bound_37.
      rewrite decode_encode_bytes by exact bound_38.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ExecutionReportMessage.

  Module OrderMassCancelReportMessage.

    (** OrderMassCancelReportMessage *)
    Record t := {
      sending_time : N;
      time_stamp : N;
      request_time : N;
      cl_ord_id : N;
      total_affected_orders : N;
      msg_seq_num : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (time_stamp record < 256 ^ N.of_nat 8)%N /\
      (request_time record < 256 ^ N.of_nat 8)%N /\
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (total_affected_orders record < 256 ^ N.of_nat 8)%N /\
      (msg_seq_num record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (time_stamp record) ++
      encode_uint_le 8 (request_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 8 (total_affected_orders record) ++
      encode_uint_le 4 (msg_seq_num record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (time_stamp_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (request_time_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (cl_ord_id_value, bytes) =>
                      match decode_uint_le 8 bytes with
                      | None => None
                      | Some (total_affected_orders_value, bytes) =>
                          match decode_uint_le 4 bytes with
                          | None => None
                          | Some (msg_seq_num_value, bytes) =>
                              Some ({| sending_time := sending_time_value; time_stamp := time_stamp_value; request_time := request_time_value; cl_ord_id := cl_ord_id_value; total_affected_orders := total_affected_orders_value; msg_seq_num := msg_seq_num_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 44.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End OrderMassCancelReportMessage.

End MoexAstsOrderEntryV12Server.
