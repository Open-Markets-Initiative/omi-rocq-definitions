From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * London Stock Exchange Market Data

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
      - a field present only on a condition
      - a block whose stated length holds more than its fields
      - a run counted by a field

    License: MIT No Attribution
  *)

Module NdfMatchingMarketDataV16.

  Module SofHeader.

    (** Simple Open Framing Header *)
    Record t := {
      message_length : N;
      encoding_type : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (message_length record < 256 ^ N.of_nat 4)%N /\
      (encoding_type record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (message_length record) ++
      encode_uint 2 (encoding_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (message_length_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (encoding_type_value, bytes) =>
              Some ({| message_length := message_length_value; encoding_type := encoding_type_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 6.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SofHeader.

  Module SbeHeader.

    (** Simple Binary Encoding Header *)
    Record t := {
      block_length : N;
      template_id : N;
      schema_id : N;
      version : N;
      num_groups : N;
      num_var_data_fields : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (block_length record < 256 ^ N.of_nat 2)%N /\
      (template_id record < 256 ^ N.of_nat 2)%N /\
      (schema_id record < 256 ^ N.of_nat 2)%N /\
      (version record < 256 ^ N.of_nat 2)%N /\
      (num_groups record < 256 ^ N.of_nat 2)%N /\
      (num_var_data_fields record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (block_length record) ++
      encode_uint 2 (template_id record) ++
      encode_uint 2 (schema_id record) ++
      encode_uint 2 (version record) ++
      encode_uint 2 (num_groups record) ++
      encode_uint 2 (num_var_data_fields record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (block_length_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (template_id_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (schema_id_value, bytes) =>
                  match decode_uint 2 bytes with
                  | None => None
                  | Some (version_value, bytes) =>
                      match decode_uint 2 bytes with
                      | None => None
                      | Some (num_groups_value, bytes) =>
                          match decode_uint 2 bytes with
                          | None => None
                          | Some (num_var_data_fields_value, bytes) =>
                              Some ({| block_length := block_length_value; template_id := template_id_value; schema_id := schema_id_value; version := version_value; num_groups := num_groups_value; num_var_data_fields := num_var_data_fields_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 12.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length. reflexivity.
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
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SbeHeader.

  Module Credentials.

    (** NegotiateMessage *)
    Record t := {
      user_name : list byte;
      password : list byte;
      new_password : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (user_name record) = 11 /\
      Datatypes.length (password record) = 15 /\
      Datatypes.length (new_password record) = 15.

    Definition encode (record : t) : list byte :=
      encode_bytes 11 (user_name record) ++
      encode_bytes 15 (password record) ++
      encode_bytes 15 (new_password record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 11 bytes with
      | None => None
      | Some (user_name_value, bytes) =>
          match decode_bytes 15 bytes with
          | None => None
          | Some (password_value, bytes) =>
              match decode_bytes 15 bytes with
              | None => None
              | Some (new_password_value, bytes) =>
                  Some ({| user_name := user_name_value; password := password_value; new_password := new_password_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 41.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End Credentials.

  Module NegotiateMessage.

    (** NegotiateMessage *)
    Record t := {
      message_type : list byte;
      session_id : list byte;
      timestamp : N;
      flow : list byte;
      credentials : Credentials.t;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      Datatypes.length (session_id record) = 20 /\
      (timestamp record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (flow record) = 1 /\
      Credentials.bounded (credentials record).

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_bytes 20 (session_id record) ++
      encode_uint 8 (timestamp record) ++
      encode_bytes 1 (flow record) ++
      Credentials.encode (credentials record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_bytes 20 bytes with
          | None => None
          | Some (session_id_value, bytes) =>
              match decode_uint 8 bytes with
              | None => None
              | Some (timestamp_value, bytes) =>
                  match decode_bytes 1 bytes with
                  | None => None
                  | Some (flow_value, bytes) =>
                      match Credentials.decode bytes with
                      | None => None
                      | Some (credentials_value, bytes) =>
                          Some ({| message_type := message_type_value; session_id := session_id_value; timestamp := timestamp_value; flow := flow_value; credentials := credentials_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 71.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length, !Credentials.encode_length. reflexivity.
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
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite Credentials.decode_encode by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec) | apply Credentials.eq_dec]. Defined.

  End NegotiateMessage.

  Module EstablishMessage.

    (** EstablishMessage *)
    Record t := {
      message_type : list byte;
      session_id : list byte;
      timestamp : N;
      keep_alive_interval : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      Datatypes.length (session_id record) = 20 /\
      (timestamp record < 256 ^ N.of_nat 8)%N /\
      (keep_alive_interval record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_bytes 20 (session_id record) ++
      encode_uint 8 (timestamp record) ++
      encode_uint 4 (keep_alive_interval record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_bytes 20 bytes with
          | None => None
          | Some (session_id_value, bytes) =>
              match decode_uint 8 bytes with
              | None => None
              | Some (timestamp_value, bytes) =>
                  match decode_uint 4 bytes with
                  | None => None
                  | Some (keep_alive_interval_value, bytes) =>
                      Some ({| message_type := message_type_value; session_id := session_id_value; timestamp := timestamp_value; keep_alive_interval := keep_alive_interval_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 33.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End EstablishMessage.

  Module HeartbeatMessage.

    (** HeartbeatMessage *)
    Record t := {
      message_type : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          Some ({| message_type := message_type_value |}, bytes)
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 1.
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

  End HeartbeatMessage.

  Module Classification.

    (** TopicMessage *)
    Record t := {
      md_partition_id : N;
      md_instance_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_partition_id record < 256 ^ N.of_nat 1)%N /\
      (md_instance_id record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (md_partition_id record) ++
      encode_uint 1 (md_instance_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (md_partition_id_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (md_instance_id_value, bytes) =>
              Some ({| md_partition_id := md_partition_id_value; md_instance_id := md_instance_id_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 2.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End Classification.

  Module TopicMessage.

    (** TopicMessage *)
    Record t := {
      message_type : list byte;
      session_id : list byte;
      flow : list byte;
      classification : Classification.t;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      Datatypes.length (session_id record) = 20 /\
      Datatypes.length (flow record) = 1 /\
      Classification.bounded (classification record).

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_bytes 20 (session_id record) ++
      encode_bytes 1 (flow record) ++
      Classification.encode (classification record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_bytes 20 bytes with
          | None => None
          | Some (session_id_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (flow_value, bytes) =>
                  match Classification.decode bytes with
                  | None => None
                  | Some (classification_value, bytes) =>
                      Some ({| message_type := message_type_value; session_id := session_id_value; flow := flow_value; classification := classification_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 24.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !Classification.encode_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite Classification.decode_encode by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec) | apply Classification.eq_dec]. Defined.

  End TopicMessage.

  Module ContextMessage.

    (** ContextMessage *)
    Record t := {
      message_type : list byte;
      session_id : list byte;
      next_seq_no : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      Datatypes.length (session_id record) = 20 /\
      (next_seq_no record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_bytes 20 (session_id record) ++
      encode_uint 8 (next_seq_no record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_bytes 20 bytes with
          | None => None
          | Some (session_id_value, bytes) =>
              match decode_uint 8 bytes with
              | None => None
              | Some (next_seq_no_value, bytes) =>
                  Some ({| message_type := message_type_value; session_id := session_id_value; next_seq_no := next_seq_no_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 29.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ContextMessage.

  Module FinishedSendingMessage.

    (** FinishedSendingMessage *)
    Record t := {
      message_type : list byte;
      session_id : list byte;
      last_seq_no : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      Datatypes.length (session_id record) = 20 /\
      (last_seq_no record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_bytes 20 (session_id record) ++
      encode_uint 8 (last_seq_no record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_bytes 20 bytes with
          | None => None
          | Some (session_id_value, bytes) =>
              match decode_uint 8 bytes with
              | None => None
              | Some (last_seq_no_value, bytes) =>
                  Some ({| message_type := message_type_value; session_id := session_id_value; last_seq_no := last_seq_no_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 29.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End FinishedSendingMessage.

  Module SecurityDefinitionRequestMessage.

    (** SecurityDefinitionRequestMessage *)
    Record t := {
      security_req_id : list byte;
      subscription_request_type_subscription_request_type_enum_sec_def : list byte;
      security_request_type : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (security_req_id record) = 8 /\
      Datatypes.length (subscription_request_type_subscription_request_type_enum_sec_def record) = 1 /\
      Datatypes.length (security_request_type record) = 1.

    Definition encode (record : t) : list byte :=
      encode_bytes 8 (security_req_id record) ++
      encode_bytes 1 (subscription_request_type_subscription_request_type_enum_sec_def record) ++
      encode_bytes 1 (security_request_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 8 bytes with
      | None => None
      | Some (security_req_id_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (subscription_request_type_subscription_request_type_enum_sec_def_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (security_request_type_value, bytes) =>
                  Some ({| security_req_id := security_req_id_value; subscription_request_type_subscription_request_type_enum_sec_def := subscription_request_type_subscription_request_type_enum_sec_def_value; security_request_type := security_request_type_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 10.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End SecurityDefinitionRequestMessage.

  Module GroupSizeEncoding.

    (** groupSizeEncoding *)
    Record t := {
      block_length : N;
      num_in_group : N;
      num_groups : N;
      num_var_data_fields : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (block_length record < 256 ^ N.of_nat 2)%N /\
      (num_in_group record < 256 ^ N.of_nat 2)%N /\
      (num_groups record < 256 ^ N.of_nat 2)%N /\
      (num_var_data_fields record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (block_length record) ++
      encode_uint 2 (num_in_group record) ++
      encode_uint 2 (num_groups record) ++
      encode_uint 2 (num_var_data_fields record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (block_length_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (num_in_group_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (num_groups_value, bytes) =>
                  match decode_uint 2 bytes with
                  | None => None
                  | Some (num_var_data_fields_value, bytes) =>
                      Some ({| block_length := block_length_value; num_in_group := num_in_group_value; num_groups := num_groups_value; num_var_data_fields := num_var_data_fields_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 8.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End GroupSizeEncoding.

  Module SecurityStatusMessage.

    (** SecurityStatusMessage *)
    Record t := {
      transact_time : N;
      appl_id : list byte;
      appl_seq_no : N;
      security_id : list byte;
      md_security_trading_status : N;
      md_sub_book_type : N;
      md_halt_reason : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (transact_time record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (appl_id record) = 8 /\
      (appl_seq_no record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (security_id record) = 10 /\
      (md_security_trading_status record < 256 ^ N.of_nat 1)%N /\
      (md_sub_book_type record < 256 ^ N.of_nat 1)%N /\
      (md_halt_reason record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 8 (transact_time record) ++
      encode_bytes 8 (appl_id record) ++
      encode_uint 8 (appl_seq_no record) ++
      encode_bytes 10 (security_id record) ++
      encode_uint 1 (md_security_trading_status record) ++
      encode_uint 1 (md_sub_book_type record) ++
      encode_uint 1 (md_halt_reason record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 8 bytes with
      | None => None
      | Some (transact_time_value, bytes) =>
          match decode_bytes 8 bytes with
          | None => None
          | Some (appl_id_value, bytes) =>
              match decode_uint 8 bytes with
              | None => None
              | Some (appl_seq_no_value, bytes) =>
                  match decode_bytes 10 bytes with
                  | None => None
                  | Some (security_id_value, bytes) =>
                      match decode_uint 1 bytes with
                      | None => None
                      | Some (md_security_trading_status_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (md_sub_book_type_value, bytes) =>
                              match decode_uint 1 bytes with
                              | None => None
                              | Some (md_halt_reason_value, bytes) =>
                                  Some ({| transact_time := transact_time_value; appl_id := appl_id_value; appl_seq_no := appl_seq_no_value; security_id := security_id_value; md_security_trading_status := md_security_trading_status_value; md_sub_book_type := md_sub_book_type_value; md_halt_reason := md_halt_reason_value |}, bytes)
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 37.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 bound_6]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End SecurityStatusMessage.

End NdfMatchingMarketDataV16.
