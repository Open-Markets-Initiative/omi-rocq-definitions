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

Module MoexAstsOrderEntryV12Client.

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

  Module RetransmitRequestMessage.

    (** RetransmitRequestMessage *)
    Record t := {
      sending_time : N;
      begin_seq_no : N;
      count : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (begin_seq_no record < 256 ^ N.of_nat 8)%N /\
      (count record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (begin_seq_no record) ++
      encode_uint_le 4 (count record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (begin_seq_no_value, bytes) =>
              match decode_uint_le 4 bytes with
              | None => None
              | Some (count_value, bytes) =>
                  Some ({| sending_time := sending_time_value; begin_seq_no := begin_seq_no_value; count := count_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 20.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End RetransmitRequestMessage.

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

  Module EstablishMessage.

    (** EstablishMessage *)
    Record t := {
      sending_time : N;
      keep_alive_interval : N;
      username : list byte;
      password : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (keep_alive_interval record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (username record) = 12 /\
      Datatypes.length (password record) = 8.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 2 (keep_alive_interval record) ++
      encode_bytes 12 (username record) ++
      encode_bytes 8 (password record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (keep_alive_interval_value, bytes) =>
              match decode_bytes 12 bytes with
              | None => None
              | Some (username_value, bytes) =>
                  match decode_bytes 8 bytes with
                  | None => None
                  | Some (password_value, bytes) =>
                      Some ({| sending_time := sending_time_value; keep_alive_interval := keep_alive_interval_value; username := username_value; password := password_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 30.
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
      rewrite decode_encode_bytes by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End EstablishMessage.

  Module ChangePasswordMessage.

    (** ChangePasswordMessage *)
    Record t := {
      sending_time : N;
      password : list byte;
      new_password : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (password record) = 8 /\
      Datatypes.length (new_password record) = 8.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_bytes 8 (password record) ++
      encode_bytes 8 (new_password record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_bytes 8 bytes with
          | None => None
          | Some (password_value, bytes) =>
              match decode_bytes 8 bytes with
              | None => None
              | Some (new_password_value, bytes) =>
                  Some ({| sending_time := sending_time_value; password := password_value; new_password := new_password_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 24.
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
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ChangePasswordMessage.

  Module NewOrderSingleMessage.

    (** NewOrderSingleMessage *)
    Record t := {
      sending_time : N;
      cl_ord_id : N;
      effective_time : N;
      price : N;
      order_qty : N;
      max_floor : N;
      cash_order_qty : N;
      side : N;
      ord_type : list byte;
      max_price_levels : N;
      time_in_force_optional : N;
      order_restriction_optional : N;
      trade_thru_time : list byte;
      liquidity_type : list byte;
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
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (effective_time record < 256 ^ N.of_nat 8)%N /\
      (price record < 256 ^ N.of_nat 8)%N /\
      (order_qty record < 256 ^ N.of_nat 8)%N /\
      (max_floor record < 256 ^ N.of_nat 8)%N /\
      (cash_order_qty record < 256 ^ N.of_nat 8)%N /\
      (side record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (ord_type record) = 1 /\
      (max_price_levels record < 256 ^ N.of_nat 1)%N /\
      (time_in_force_optional record < 256 ^ N.of_nat 1)%N /\
      (order_restriction_optional record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (trade_thru_time record) = 1 /\
      Datatypes.length (liquidity_type record) = 1 /\
      Datatypes.length (account record) = 12 /\
      Datatypes.length (secondary_cl_ord_id record) = 12 /\
      Datatypes.length (client_code record) = 12 /\
      Datatypes.length (board record) = 4 /\
      Datatypes.length (symbol record) = 12 /\
      Datatypes.length (broker_ref record) = 20 /\
      Datatypes.length (compliance_id record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 8 (effective_time record) ++
      encode_uint_le 8 (price record) ++
      encode_uint_le 8 (order_qty record) ++
      encode_uint_le 8 (max_floor record) ++
      encode_uint_le 8 (cash_order_qty record) ++
      encode_uint 1 (side record) ++
      encode_bytes 1 (ord_type record) ++
      encode_uint 1 (max_price_levels record) ++
      encode_uint 1 (time_in_force_optional record) ++
      encode_uint 1 (order_restriction_optional record) ++
      encode_bytes 1 (trade_thru_time record) ++
      encode_bytes 1 (liquidity_type record) ++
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
          | Some (cl_ord_id_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (effective_time_value, bytes) =>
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
                                              | Some (time_in_force_optional_value, bytes) =>
                                                  match decode_uint 1 bytes with
                                                  | None => None
                                                  | Some (order_restriction_optional_value, bytes) =>
                                                      match decode_bytes 1 bytes with
                                                      | None => None
                                                      | Some (trade_thru_time_value, bytes) =>
                                                          match decode_bytes 1 bytes with
                                                          | None => None
                                                          | Some (liquidity_type_value, bytes) =>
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
                                                                                          Some ({| sending_time := sending_time_value; cl_ord_id := cl_ord_id_value; effective_time := effective_time_value; price := price_value; order_qty := order_qty_value; max_floor := max_floor_value; cash_order_qty := cash_order_qty_value; side := side_value; ord_type := ord_type_value; max_price_levels := max_price_levels_value; time_in_force_optional := time_in_force_optional_value; order_restriction_optional := order_restriction_optional_value; trade_thru_time := trade_thru_time_value; liquidity_type := liquidity_type_value; account := account_value; secondary_cl_ord_id := secondary_cl_ord_id_value; client_code := client_code_value; board := board_value; symbol := symbol_value; broker_ref := broker_ref_value; compliance_id := compliance_id_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 136.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 [bound_17 [bound_18 [bound_19 bound_20]]]]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint by exact bound_7.
      rewrite decode_encode_bytes by exact bound_8.
      rewrite decode_encode_uint by exact bound_9.
      rewrite decode_encode_uint by exact bound_10.
      rewrite decode_encode_uint by exact bound_11.
      rewrite decode_encode_bytes by exact bound_12.
      rewrite decode_encode_bytes by exact bound_13.
      rewrite decode_encode_bytes by exact bound_14.
      rewrite decode_encode_bytes by exact bound_15.
      rewrite decode_encode_bytes by exact bound_16.
      rewrite decode_encode_bytes by exact bound_17.
      rewrite decode_encode_bytes by exact bound_18.
      rewrite decode_encode_bytes by exact bound_19.
      rewrite decode_encode_bytes by exact bound_20.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End NewOrderSingleMessage.

  Module OrderCancelRequestMessage.

    (** OrderCancelRequestMessage *)
    Record t := {
      sending_time : N;
      cl_ord_id : N;
      orig_cl_ord_id : N;
      order_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (orig_cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (order_id record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 8 (orig_cl_ord_id record) ++
      encode_uint_le 8 (order_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (cl_ord_id_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (orig_cl_ord_id_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (order_id_value, bytes) =>
                      Some ({| sending_time := sending_time_value; cl_ord_id := cl_ord_id_value; orig_cl_ord_id := orig_cl_ord_id_value; order_id := order_id_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 32.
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

  End OrderCancelRequestMessage.

  Module OrderMassCancelRequestMessage.

    (** OrderMassCancelRequestMessage *)
    Record t := {
      sending_time : N;
      cl_ord_id : N;
      side_optional : N;
      account : list byte;
      secondary_cl_ord_id : list byte;
      client_code : list byte;
      board : list byte;
      symbol : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (side_optional record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (account record) = 12 /\
      Datatypes.length (secondary_cl_ord_id record) = 12 /\
      Datatypes.length (client_code record) = 12 /\
      Datatypes.length (board record) = 4 /\
      Datatypes.length (symbol record) = 12.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint 1 (side_optional record) ++
      encode_bytes 12 (account record) ++
      encode_bytes 12 (secondary_cl_ord_id record) ++
      encode_bytes 12 (client_code record) ++
      encode_bytes 4 (board record) ++
      encode_bytes 12 (symbol record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (sending_time_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (cl_ord_id_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (side_optional_value, bytes) =>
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
                                      Some ({| sending_time := sending_time_value; cl_ord_id := cl_ord_id_value; side_optional := side_optional_value; account := account_value; secondary_cl_ord_id := secondary_cl_ord_id_value; client_code := client_code_value; board := board_value; symbol := symbol_value |}, bytes)
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 69.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 bound_7]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OrderMassCancelRequestMessage.

  Module OrderReplaceRequestMessage.

    (** OrderReplaceRequestMessage *)
    Record t := {
      sending_time : N;
      cl_ord_id : N;
      order_id : N;
      orig_cl_ord_id : N;
      price : N;
      order_qty : N;
      side : N;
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
      (cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (order_id record < 256 ^ N.of_nat 8)%N /\
      (orig_cl_ord_id record < 256 ^ N.of_nat 8)%N /\
      (price record < 256 ^ N.of_nat 8)%N /\
      (order_qty record < 256 ^ N.of_nat 8)%N /\
      (side record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (account record) = 12 /\
      Datatypes.length (secondary_cl_ord_id record) = 12 /\
      Datatypes.length (client_code record) = 12 /\
      Datatypes.length (board record) = 4 /\
      Datatypes.length (symbol record) = 12 /\
      Datatypes.length (broker_ref record) = 20 /\
      Datatypes.length (compliance_id record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (sending_time record) ++
      encode_uint_le 8 (cl_ord_id record) ++
      encode_uint_le 8 (order_id record) ++
      encode_uint_le 8 (orig_cl_ord_id record) ++
      encode_uint_le 8 (price record) ++
      encode_uint_le 8 (order_qty record) ++
      encode_uint 1 (side record) ++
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
          | Some (cl_ord_id_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (order_id_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (orig_cl_ord_id_value, bytes) =>
                      match decode_uint_le 8 bytes with
                      | None => None
                      | Some (price_value, bytes) =>
                          match decode_uint_le 8 bytes with
                          | None => None
                          | Some (order_qty_value, bytes) =>
                              match decode_uint 1 bytes with
                              | None => None
                              | Some (side_value, bytes) =>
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
                                                              Some ({| sending_time := sending_time_value; cl_ord_id := cl_ord_id_value; order_id := order_id_value; orig_cl_ord_id := orig_cl_ord_id_value; price := price_value; order_qty := order_qty_value; side := side_value; account := account_value; secondary_cl_ord_id := secondary_cl_ord_id_value; client_code := client_code_value; board := board_value; symbol := symbol_value; broker_ref := broker_ref_value; compliance_id := compliance_id_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 122.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 bound_13]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_bytes by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_bytes by exact bound_10.
      rewrite decode_encode_bytes by exact bound_11.
      rewrite decode_encode_bytes by exact bound_12.
      rewrite decode_encode_bytes by exact bound_13.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OrderReplaceRequestMessage.

End MoexAstsOrderEntryV12Client.
