From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Box Options Market Binary Retransmission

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
      - a field read in bits
      - a run counted by a field

    License: MIT No Attribution
  *)

Module BoxOptionsBinaryRetransmissionV10.

  Module MessageHeader.

    (** Message Header of every Technical and Business message (3.1.3) *)
    Record t := {
      message_length : N;
      message_type : N;
      message_header_filler : list byte;
      time_offset_from_reference_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (message_length record < 256 ^ N.of_nat 2)%N /\
      (message_type record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (message_header_filler record) = 1 /\
      (time_offset_from_reference_time record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (message_length record) ++
      encode_uint 1 (message_type record) ++
      encode_bytes 1 (message_header_filler record) ++
      encode_uint_le 4 (time_offset_from_reference_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (message_length_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (message_type_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (message_header_filler_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (time_offset_from_reference_time_value, bytes) =>
                      Some ({| message_length := message_length_value; message_type := message_type_value; message_header_filler := message_header_filler_value; time_offset_from_reference_time := time_offset_from_reference_time_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 8.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 bound_3]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End MessageHeader.

  Module LoginMessage.

    (** This message is used by Data Recipients to login to the TCP Retransmission Service. *)
    Record t := {
      user : list byte;
      password : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (user record) = 16 /\
      Datatypes.length (password record) = 16.

    Definition encode (record : t) : list byte :=
      encode_bytes 16 (user record) ++
      encode_bytes 16 (password record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 16 bytes with
      | None => None
      | Some (user_value, bytes) =>
          match decode_bytes 16 bytes with
          | None => None
          | Some (password_value, bytes) =>
              Some ({| user := user_value; password := password_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 32.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End LoginMessage.

  Module RetransmissionRequestMessage.

    (** This message is used by Data Recipient to request retransmission of messages by Retransmission Request Types. *)
    Record t := {
      line_name : list byte;
      filler_7 : list byte;
      start_message_sequence_number : N;
      end_message_sequence_number : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (line_name record) = 1 /\
      Datatypes.length (filler_7 record) = 7 /\
      (start_message_sequence_number record < 256 ^ N.of_nat 8)%N /\
      (end_message_sequence_number record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (line_name record) ++
      encode_bytes 7 (filler_7 record) ++
      encode_uint_le 8 (start_message_sequence_number record) ++
      encode_uint_le 8 (end_message_sequence_number record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (line_name_value, bytes) =>
          match decode_bytes 7 bytes with
          | None => None
          | Some (filler_7_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (start_message_sequence_number_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (end_message_sequence_number_value, bytes) =>
                      Some ({| line_name := line_name_value; filler_7 := filler_7_value; start_message_sequence_number := start_message_sequence_number_value; end_message_sequence_number := end_message_sequence_number_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 24.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End RetransmissionRequestMessage.

  Module HeartbeatMessage.

    (** The Heartbeat message is sent out if no messages are sent by BOX for more than one second after the broadcast has started. *)
    Record t := {
      time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (time_value, bytes) =>
          Some ({| time := time_value |}, bytes)
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 8.
    Proof.
      intros record. unfold encode.
      rewrite !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      unfold decode, encode.
      rewrite decode_encode_uint_le by exact bound.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End HeartbeatMessage.

  Module ErrorMessage.

    (** This message will be sent to indicate an error. *)
    Record t := {
      message_type_in_error : N;
      error_code : N;
      filler_6 : list byte;
      error_text : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (message_type_in_error record < 256 ^ N.of_nat 1)%N /\
      (error_code record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_6 record) = 6 /\
      Datatypes.length (error_text record) = 80.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (message_type_in_error record) ++
      encode_uint 1 (error_code record) ++
      encode_bytes 6 (filler_6 record) ++
      encode_bytes 80 (error_text record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (message_type_in_error_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (error_code_value, bytes) =>
              match decode_bytes 6 bytes with
              | None => None
              | Some (filler_6_value, bytes) =>
                  match decode_bytes 80 bytes with
                  | None => None
                  | Some (error_text_value, bytes) =>
                      Some ({| message_type_in_error := message_type_in_error_value; error_code := error_code_value; filler_6 := filler_6_value; error_text := error_text_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 88.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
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
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ErrorMessage.

  Module NonFlexOptionInstrumentMessage.

    (** Non-FLEX Option Instrument *)
    Record t := {
      product_id : N;
      unique_group_id : N;
      group : list byte;
      instrument_id : list byte;
      root_symbol : list byte;
      expiration_year : N;
      expiration_month : N;
      expiration_day : N;
      call_put_code : N;
      option_type : N;
      strike_price : N;
      underlying_symbol : list byte;
      tick_increment_indicator : list byte;
      posting_action : N;
      filler_11 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (unique_group_id record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (group record) = 2 /\
      Datatypes.length (instrument_id record) = 4 /\
      Datatypes.length (root_symbol record) = 6 /\
      (expiration_year record < 256 ^ N.of_nat 2)%N /\
      (expiration_month record < 256 ^ N.of_nat 1)%N /\
      (expiration_day record < 256 ^ N.of_nat 1)%N /\
      (call_put_code record < 256 ^ N.of_nat 1)%N /\
      (option_type record < 256 ^ N.of_nat 1)%N /\
      (strike_price record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (underlying_symbol record) = 10 /\
      Datatypes.length (tick_increment_indicator record) = 2 /\
      (posting_action record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_11 record) = 11.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 2 (unique_group_id record) ++
      encode_bytes 2 (group record) ++
      encode_bytes 4 (instrument_id record) ++
      encode_bytes 6 (root_symbol record) ++
      encode_uint_le 2 (expiration_year record) ++
      encode_uint 1 (expiration_month record) ++
      encode_uint 1 (expiration_day record) ++
      encode_uint 1 (call_put_code record) ++
      encode_uint 1 (option_type record) ++
      encode_uint_le 8 (strike_price record) ++
      encode_bytes 10 (underlying_symbol record) ++
      encode_bytes 2 (tick_increment_indicator record) ++
      encode_uint 1 (posting_action record) ++
      encode_bytes 11 (filler_11 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (unique_group_id_value, bytes) =>
              match decode_bytes 2 bytes with
              | None => None
              | Some (group_value, bytes) =>
                  match decode_bytes 4 bytes with
                  | None => None
                  | Some (instrument_id_value, bytes) =>
                      match decode_bytes 6 bytes with
                      | None => None
                      | Some (root_symbol_value, bytes) =>
                          match decode_uint_le 2 bytes with
                          | None => None
                          | Some (expiration_year_value, bytes) =>
                              match decode_uint 1 bytes with
                              | None => None
                              | Some (expiration_month_value, bytes) =>
                                  match decode_uint 1 bytes with
                                  | None => None
                                  | Some (expiration_day_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (call_put_code_value, bytes) =>
                                          match decode_uint 1 bytes with
                                          | None => None
                                          | Some (option_type_value, bytes) =>
                                              match decode_uint_le 8 bytes with
                                              | None => None
                                              | Some (strike_price_value, bytes) =>
                                                  match decode_bytes 10 bytes with
                                                  | None => None
                                                  | Some (underlying_symbol_value, bytes) =>
                                                      match decode_bytes 2 bytes with
                                                      | None => None
                                                      | Some (tick_increment_indicator_value, bytes) =>
                                                          match decode_uint 1 bytes with
                                                          | None => None
                                                          | Some (posting_action_value, bytes) =>
                                                              match decode_bytes 11 bytes with
                                                              | None => None
                                                              | Some (filler_11_value, bytes) =>
                                                                  Some ({| product_id := product_id_value; unique_group_id := unique_group_id_value; group := group_value; instrument_id := instrument_id_value; root_symbol := root_symbol_value; expiration_year := expiration_year_value; expiration_month := expiration_month_value; expiration_day := expiration_day_value; call_put_code := call_put_code_value; option_type := option_type_value; strike_price := strike_price_value; underlying_symbol := underlying_symbol_value; tick_increment_indicator := tick_increment_indicator_value; posting_action := posting_action_value; filler_11 := filler_11_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 56.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 bound_14]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      rewrite decode_encode_uint by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_uint by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_bytes by exact bound_11.
      rewrite decode_encode_bytes by exact bound_12.
      rewrite decode_encode_uint by exact bound_13.
      rewrite decode_encode_bytes by exact bound_14.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End NonFlexOptionInstrumentMessage.

  Module FlexOptionInstrumentMessage.

    (** FLEX Option Instrument *)
    Record t := {
      product_id : N;
      unique_group_id : N;
      group : list byte;
      instrument_id : list byte;
      root_symbol : list byte;
      expiration_year : N;
      expiration_month : N;
      expiration_day : N;
      call_put_code : N;
      option_type : N;
      strike_price : N;
      underlying_symbol : list byte;
      tick_increment_indicator : list byte;
      posting_action : N;
      filler_11 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (unique_group_id record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (group record) = 2 /\
      Datatypes.length (instrument_id record) = 4 /\
      Datatypes.length (root_symbol record) = 6 /\
      (expiration_year record < 256 ^ N.of_nat 2)%N /\
      (expiration_month record < 256 ^ N.of_nat 1)%N /\
      (expiration_day record < 256 ^ N.of_nat 1)%N /\
      (call_put_code record < 256 ^ N.of_nat 1)%N /\
      (option_type record < 256 ^ N.of_nat 1)%N /\
      (strike_price record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (underlying_symbol record) = 10 /\
      Datatypes.length (tick_increment_indicator record) = 2 /\
      (posting_action record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_11 record) = 11.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 2 (unique_group_id record) ++
      encode_bytes 2 (group record) ++
      encode_bytes 4 (instrument_id record) ++
      encode_bytes 6 (root_symbol record) ++
      encode_uint_le 2 (expiration_year record) ++
      encode_uint 1 (expiration_month record) ++
      encode_uint 1 (expiration_day record) ++
      encode_uint 1 (call_put_code record) ++
      encode_uint 1 (option_type record) ++
      encode_uint_le 8 (strike_price record) ++
      encode_bytes 10 (underlying_symbol record) ++
      encode_bytes 2 (tick_increment_indicator record) ++
      encode_uint 1 (posting_action record) ++
      encode_bytes 11 (filler_11 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (unique_group_id_value, bytes) =>
              match decode_bytes 2 bytes with
              | None => None
              | Some (group_value, bytes) =>
                  match decode_bytes 4 bytes with
                  | None => None
                  | Some (instrument_id_value, bytes) =>
                      match decode_bytes 6 bytes with
                      | None => None
                      | Some (root_symbol_value, bytes) =>
                          match decode_uint_le 2 bytes with
                          | None => None
                          | Some (expiration_year_value, bytes) =>
                              match decode_uint 1 bytes with
                              | None => None
                              | Some (expiration_month_value, bytes) =>
                                  match decode_uint 1 bytes with
                                  | None => None
                                  | Some (expiration_day_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (call_put_code_value, bytes) =>
                                          match decode_uint 1 bytes with
                                          | None => None
                                          | Some (option_type_value, bytes) =>
                                              match decode_uint_le 8 bytes with
                                              | None => None
                                              | Some (strike_price_value, bytes) =>
                                                  match decode_bytes 10 bytes with
                                                  | None => None
                                                  | Some (underlying_symbol_value, bytes) =>
                                                      match decode_bytes 2 bytes with
                                                      | None => None
                                                      | Some (tick_increment_indicator_value, bytes) =>
                                                          match decode_uint 1 bytes with
                                                          | None => None
                                                          | Some (posting_action_value, bytes) =>
                                                              match decode_bytes 11 bytes with
                                                              | None => None
                                                              | Some (filler_11_value, bytes) =>
                                                                  Some ({| product_id := product_id_value; unique_group_id := unique_group_id_value; group := group_value; instrument_id := instrument_id_value; root_symbol := root_symbol_value; expiration_year := expiration_year_value; expiration_month := expiration_month_value; expiration_day := expiration_day_value; call_put_code := call_put_code_value; option_type := option_type_value; strike_price := strike_price_value; underlying_symbol := underlying_symbol_value; tick_increment_indicator := tick_increment_indicator_value; posting_action := posting_action_value; filler_11 := filler_11_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 56.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 bound_14]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      rewrite decode_encode_uint by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_uint by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_bytes by exact bound_11.
      rewrite decode_encode_bytes by exact bound_12.
      rewrite decode_encode_uint by exact bound_13.
      rewrite decode_encode_bytes by exact bound_14.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End FlexOptionInstrumentMessage.

  Module OptionRequestForQuoteMessage.

    (** This message is sent out to Data Recipients to request a quote on a given Product ID. *)
    Record t := {
      product_id : N;
      size_long : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (size_long record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (size_long record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (size_long_value, bytes) =>
              Some ({| product_id := product_id_value; size_long := size_long_value |}, bytes)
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

  End OptionRequestForQuoteMessage.

  Module OptionTradeMessage.

    (** Option Trade *)
    Record t := {
      product_id : N;
      trade_number : N;
      trade_price : N;
      trade_volume : N;
      trade_indicator_opra_code : list byte;
      customer_indicator : N;
      filler_2 : list byte;
      match_number : list byte;
      auction_id : N;
      filler_12 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (trade_number record < 256 ^ N.of_nat 4)%N /\
      (trade_price record < 256 ^ N.of_nat 8)%N /\
      (trade_volume record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trade_indicator_opra_code record) = 1 /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_2 record) = 2 /\
      Datatypes.length (match_number record) = 8 /\
      (auction_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (filler_12 record) = 12.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (trade_number record) ++
      encode_uint_le 8 (trade_price record) ++
      encode_uint_le 4 (trade_volume record) ++
      encode_bytes 1 (trade_indicator_opra_code record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 2 (filler_2 record) ++
      encode_bytes 8 (match_number record) ++
      encode_uint_le 4 (auction_id record) ++
      encode_bytes 12 (filler_12 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (trade_number_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (trade_price_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (trade_volume_value, bytes) =>
                      match decode_bytes 1 bytes with
                      | None => None
                      | Some (trade_indicator_opra_code_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (customer_indicator_value, bytes) =>
                              match decode_bytes 2 bytes with
                              | None => None
                              | Some (filler_2_value, bytes) =>
                                  match decode_bytes 8 bytes with
                                  | None => None
                                  | Some (match_number_value, bytes) =>
                                      match decode_uint_le 4 bytes with
                                      | None => None
                                      | Some (auction_id_value, bytes) =>
                                          match decode_bytes 12 bytes with
                                          | None => None
                                          | Some (filler_12_value, bytes) =>
                                              Some ({| product_id := product_id_value; trade_number := trade_number_value; trade_price := trade_price_value; trade_volume := trade_volume_value; trade_indicator_opra_code := trade_indicator_opra_code_value; customer_indicator := customer_indicator_value; filler_2 := filler_2_value; match_number := match_number_value; auction_id := auction_id_value; filler_12 := filler_12_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 bound_9]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_uint_le by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OptionTradeMessage.

  Module OptionTradeCancelMessage.

    (** Option Trade Cancel *)
    Record t := {
      product_id : N;
      trade_number : N;
      trade_price : N;
      trade_volume : N;
      trade_indicator_opra_code : list byte;
      customer_indicator : N;
      filler_2 : list byte;
      match_number : list byte;
      auction_id : N;
      filler_12 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (trade_number record < 256 ^ N.of_nat 4)%N /\
      (trade_price record < 256 ^ N.of_nat 8)%N /\
      (trade_volume record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trade_indicator_opra_code record) = 1 /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_2 record) = 2 /\
      Datatypes.length (match_number record) = 8 /\
      (auction_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (filler_12 record) = 12.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (trade_number record) ++
      encode_uint_le 8 (trade_price record) ++
      encode_uint_le 4 (trade_volume record) ++
      encode_bytes 1 (trade_indicator_opra_code record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 2 (filler_2 record) ++
      encode_bytes 8 (match_number record) ++
      encode_uint_le 4 (auction_id record) ++
      encode_bytes 12 (filler_12 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (trade_number_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (trade_price_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (trade_volume_value, bytes) =>
                      match decode_bytes 1 bytes with
                      | None => None
                      | Some (trade_indicator_opra_code_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (customer_indicator_value, bytes) =>
                              match decode_bytes 2 bytes with
                              | None => None
                              | Some (filler_2_value, bytes) =>
                                  match decode_bytes 8 bytes with
                                  | None => None
                                  | Some (match_number_value, bytes) =>
                                      match decode_uint_le 4 bytes with
                                      | None => None
                                      | Some (auction_id_value, bytes) =>
                                          match decode_bytes 12 bytes with
                                          | None => None
                                          | Some (filler_12_value, bytes) =>
                                              Some ({| product_id := product_id_value; trade_number := trade_number_value; trade_price := trade_price_value; trade_volume := trade_volume_value; trade_indicator_opra_code := trade_indicator_opra_code_value; customer_indicator := customer_indicator_value; filler_2 := filler_2_value; match_number := match_number_value; auction_id := auction_id_value; filler_12 := filler_12_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 bound_9]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_uint_le by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OptionTradeCancelMessage.

  Module ComplexOrderTradeMessage.

    (** Complex Order Trade *)
    Record t := {
      product_id : N;
      trade_number : N;
      trade_price : N;
      trade_volume : N;
      trade_indicator_opra_code : list byte;
      customer_indicator : N;
      filler_2 : list byte;
      match_number : list byte;
      auction_id : N;
      filler_12 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (trade_number record < 256 ^ N.of_nat 4)%N /\
      (trade_price record < 256 ^ N.of_nat 8)%N /\
      (trade_volume record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trade_indicator_opra_code record) = 1 /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_2 record) = 2 /\
      Datatypes.length (match_number record) = 8 /\
      (auction_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (filler_12 record) = 12.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (trade_number record) ++
      encode_uint_le 8 (trade_price record) ++
      encode_uint_le 4 (trade_volume record) ++
      encode_bytes 1 (trade_indicator_opra_code record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 2 (filler_2 record) ++
      encode_bytes 8 (match_number record) ++
      encode_uint_le 4 (auction_id record) ++
      encode_bytes 12 (filler_12 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (trade_number_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (trade_price_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (trade_volume_value, bytes) =>
                      match decode_bytes 1 bytes with
                      | None => None
                      | Some (trade_indicator_opra_code_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (customer_indicator_value, bytes) =>
                              match decode_bytes 2 bytes with
                              | None => None
                              | Some (filler_2_value, bytes) =>
                                  match decode_bytes 8 bytes with
                                  | None => None
                                  | Some (match_number_value, bytes) =>
                                      match decode_uint_le 4 bytes with
                                      | None => None
                                      | Some (auction_id_value, bytes) =>
                                          match decode_bytes 12 bytes with
                                          | None => None
                                          | Some (filler_12_value, bytes) =>
                                              Some ({| product_id := product_id_value; trade_number := trade_number_value; trade_price := trade_price_value; trade_volume := trade_volume_value; trade_indicator_opra_code := trade_indicator_opra_code_value; customer_indicator := customer_indicator_value; filler_2 := filler_2_value; match_number := match_number_value; auction_id := auction_id_value; filler_12 := filler_12_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 bound_9]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_uint_le by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ComplexOrderTradeMessage.

  Module ComplexOrderTradeCancelMessage.

    (** Complex Order Trade Cancel *)
    Record t := {
      product_id : N;
      trade_number : N;
      trade_price : N;
      trade_volume : N;
      trade_indicator_opra_code : list byte;
      customer_indicator : N;
      filler_2 : list byte;
      match_number : list byte;
      auction_id : N;
      filler_12 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (trade_number record < 256 ^ N.of_nat 4)%N /\
      (trade_price record < 256 ^ N.of_nat 8)%N /\
      (trade_volume record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trade_indicator_opra_code record) = 1 /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_2 record) = 2 /\
      Datatypes.length (match_number record) = 8 /\
      (auction_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (filler_12 record) = 12.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (trade_number record) ++
      encode_uint_le 8 (trade_price record) ++
      encode_uint_le 4 (trade_volume record) ++
      encode_bytes 1 (trade_indicator_opra_code record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 2 (filler_2 record) ++
      encode_bytes 8 (match_number record) ++
      encode_uint_le 4 (auction_id record) ++
      encode_bytes 12 (filler_12 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (trade_number_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (trade_price_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (trade_volume_value, bytes) =>
                      match decode_bytes 1 bytes with
                      | None => None
                      | Some (trade_indicator_opra_code_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (customer_indicator_value, bytes) =>
                              match decode_bytes 2 bytes with
                              | None => None
                              | Some (filler_2_value, bytes) =>
                                  match decode_bytes 8 bytes with
                                  | None => None
                                  | Some (match_number_value, bytes) =>
                                      match decode_uint_le 4 bytes with
                                      | None => None
                                      | Some (auction_id_value, bytes) =>
                                          match decode_bytes 12 bytes with
                                          | None => None
                                          | Some (filler_12_value, bytes) =>
                                              Some ({| product_id := product_id_value; trade_number := trade_number_value; trade_price := trade_price_value; trade_volume := trade_volume_value; trade_indicator_opra_code := trade_indicator_opra_code_value; customer_indicator := customer_indicator_value; filler_2 := filler_2_value; match_number := match_number_value; auction_id := auction_id_value; filler_12 := filler_12_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 bound_9]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_uint_le by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ComplexOrderTradeCancelMessage.

  Module OptionAuctionMessage.

    (** Option Auction *)
    Record t := {
      product_id : N;
      auction_id_or_order_id : N;
      type : N;
      auction_status : N;
      filler_5 : list byte;
      side : N;
      price_long : N;
      size_long : N;
      customer_indicator : N;
      filler_9 : list byte;
      firm_id : N;
      end_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (auction_id_or_order_id record < 256 ^ N.of_nat 4)%N /\
      (type record < 256 ^ N.of_nat 1)%N /\
      (auction_status record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_5 record) = 5 /\
      (side record < 256 ^ N.of_nat 1)%N /\
      (price_long record < 256 ^ N.of_nat 8)%N /\
      (size_long record < 256 ^ N.of_nat 4)%N /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_9 record) = 9 /\
      (firm_id record < 256 ^ N.of_nat 2)%N /\
      (end_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (auction_id_or_order_id record) ++
      encode_uint 1 (type record) ++
      encode_uint 1 (auction_status record) ++
      encode_bytes 5 (filler_5 record) ++
      encode_uint 1 (side record) ++
      encode_uint_le 8 (price_long record) ++
      encode_uint_le 4 (size_long record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 9 (filler_9 record) ++
      encode_uint_le 2 (firm_id record) ++
      encode_uint_le 8 (end_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (auction_id_or_order_id_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (type_value, bytes) =>
                  match decode_uint 1 bytes with
                  | None => None
                  | Some (auction_status_value, bytes) =>
                      match decode_bytes 5 bytes with
                      | None => None
                      | Some (filler_5_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (side_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (price_long_value, bytes) =>
                                  match decode_uint_le 4 bytes with
                                  | None => None
                                  | Some (size_long_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (customer_indicator_value, bytes) =>
                                          match decode_bytes 9 bytes with
                                          | None => None
                                          | Some (filler_9_value, bytes) =>
                                              match decode_uint_le 2 bytes with
                                              | None => None
                                              | Some (firm_id_value, bytes) =>
                                                  match decode_uint_le 8 bytes with
                                                  | None => None
                                                  | Some (end_time_value, bytes) =>
                                                      Some ({| product_id := product_id_value; auction_id_or_order_id := auction_id_or_order_id_value; type := type_value; auction_status := auction_status_value; filler_5 := filler_5_value; side := side_value; price_long := price_long_value; size_long := size_long_value; customer_indicator := customer_indicator_value; filler_9 := filler_9_value; firm_id := firm_id_value; end_time := end_time_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 bound_11]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint_le by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_uint_le by exact bound_11.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OptionAuctionMessage.

  Module OptionExpositionMessage.

    (** Option Exposition *)
    Record t := {
      product_id : N;
      auction_id_or_order_id : N;
      type : N;
      auction_status : N;
      filler_5 : list byte;
      side : N;
      price_long : N;
      size_long : N;
      customer_indicator : N;
      filler_9 : list byte;
      firm_id : N;
      end_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (auction_id_or_order_id record < 256 ^ N.of_nat 4)%N /\
      (type record < 256 ^ N.of_nat 1)%N /\
      (auction_status record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_5 record) = 5 /\
      (side record < 256 ^ N.of_nat 1)%N /\
      (price_long record < 256 ^ N.of_nat 8)%N /\
      (size_long record < 256 ^ N.of_nat 4)%N /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_9 record) = 9 /\
      (firm_id record < 256 ^ N.of_nat 2)%N /\
      (end_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (auction_id_or_order_id record) ++
      encode_uint 1 (type record) ++
      encode_uint 1 (auction_status record) ++
      encode_bytes 5 (filler_5 record) ++
      encode_uint 1 (side record) ++
      encode_uint_le 8 (price_long record) ++
      encode_uint_le 4 (size_long record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 9 (filler_9 record) ++
      encode_uint_le 2 (firm_id record) ++
      encode_uint_le 8 (end_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (auction_id_or_order_id_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (type_value, bytes) =>
                  match decode_uint 1 bytes with
                  | None => None
                  | Some (auction_status_value, bytes) =>
                      match decode_bytes 5 bytes with
                      | None => None
                      | Some (filler_5_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (side_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (price_long_value, bytes) =>
                                  match decode_uint_le 4 bytes with
                                  | None => None
                                  | Some (size_long_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (customer_indicator_value, bytes) =>
                                          match decode_bytes 9 bytes with
                                          | None => None
                                          | Some (filler_9_value, bytes) =>
                                              match decode_uint_le 2 bytes with
                                              | None => None
                                              | Some (firm_id_value, bytes) =>
                                                  match decode_uint_le 8 bytes with
                                                  | None => None
                                                  | Some (end_time_value, bytes) =>
                                                      Some ({| product_id := product_id_value; auction_id_or_order_id := auction_id_or_order_id_value; type := type_value; auction_status := auction_status_value; filler_5 := filler_5_value; side := side_value; price_long := price_long_value; size_long := size_long_value; customer_indicator := customer_indicator_value; filler_9 := filler_9_value; firm_id := firm_id_value; end_time := end_time_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 bound_11]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint_le by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_uint_le by exact bound_11.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OptionExpositionMessage.

  Module ComplexOrderAuctionMessage.

    (** Complex Order Auction *)
    Record t := {
      product_id : N;
      auction_id_or_order_id : N;
      type : N;
      auction_status : N;
      filler_5 : list byte;
      side : N;
      price_long : N;
      size_long : N;
      customer_indicator : N;
      filler_9 : list byte;
      firm_id : N;
      end_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (auction_id_or_order_id record < 256 ^ N.of_nat 4)%N /\
      (type record < 256 ^ N.of_nat 1)%N /\
      (auction_status record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_5 record) = 5 /\
      (side record < 256 ^ N.of_nat 1)%N /\
      (price_long record < 256 ^ N.of_nat 8)%N /\
      (size_long record < 256 ^ N.of_nat 4)%N /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_9 record) = 9 /\
      (firm_id record < 256 ^ N.of_nat 2)%N /\
      (end_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (auction_id_or_order_id record) ++
      encode_uint 1 (type record) ++
      encode_uint 1 (auction_status record) ++
      encode_bytes 5 (filler_5 record) ++
      encode_uint 1 (side record) ++
      encode_uint_le 8 (price_long record) ++
      encode_uint_le 4 (size_long record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 9 (filler_9 record) ++
      encode_uint_le 2 (firm_id record) ++
      encode_uint_le 8 (end_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (auction_id_or_order_id_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (type_value, bytes) =>
                  match decode_uint 1 bytes with
                  | None => None
                  | Some (auction_status_value, bytes) =>
                      match decode_bytes 5 bytes with
                      | None => None
                      | Some (filler_5_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (side_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (price_long_value, bytes) =>
                                  match decode_uint_le 4 bytes with
                                  | None => None
                                  | Some (size_long_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (customer_indicator_value, bytes) =>
                                          match decode_bytes 9 bytes with
                                          | None => None
                                          | Some (filler_9_value, bytes) =>
                                              match decode_uint_le 2 bytes with
                                              | None => None
                                              | Some (firm_id_value, bytes) =>
                                                  match decode_uint_le 8 bytes with
                                                  | None => None
                                                  | Some (end_time_value, bytes) =>
                                                      Some ({| product_id := product_id_value; auction_id_or_order_id := auction_id_or_order_id_value; type := type_value; auction_status := auction_status_value; filler_5 := filler_5_value; side := side_value; price_long := price_long_value; size_long := size_long_value; customer_indicator := customer_indicator_value; filler_9 := filler_9_value; firm_id := firm_id_value; end_time := end_time_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 bound_11]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint_le by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_uint_le by exact bound_11.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ComplexOrderAuctionMessage.

  Module ComplexOrderExpositionMessage.

    (** Complex Order Exposition *)
    Record t := {
      product_id : N;
      auction_id_or_order_id : N;
      type : N;
      auction_status : N;
      filler_5 : list byte;
      side : N;
      price_long : N;
      size_long : N;
      customer_indicator : N;
      filler_9 : list byte;
      firm_id : N;
      end_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (product_id record < 256 ^ N.of_nat 4)%N /\
      (auction_id_or_order_id record < 256 ^ N.of_nat 4)%N /\
      (type record < 256 ^ N.of_nat 1)%N /\
      (auction_status record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_5 record) = 5 /\
      (side record < 256 ^ N.of_nat 1)%N /\
      (price_long record < 256 ^ N.of_nat 8)%N /\
      (size_long record < 256 ^ N.of_nat 4)%N /\
      (customer_indicator record < 256 ^ N.of_nat 1)%N /\
      Datatypes.length (filler_9 record) = 9 /\
      (firm_id record < 256 ^ N.of_nat 2)%N /\
      (end_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 4 (product_id record) ++
      encode_uint_le 4 (auction_id_or_order_id record) ++
      encode_uint 1 (type record) ++
      encode_uint 1 (auction_status record) ++
      encode_bytes 5 (filler_5 record) ++
      encode_uint 1 (side record) ++
      encode_uint_le 8 (price_long record) ++
      encode_uint_le 4 (size_long record) ++
      encode_uint 1 (customer_indicator record) ++
      encode_bytes 9 (filler_9 record) ++
      encode_uint_le 2 (firm_id record) ++
      encode_uint_le 8 (end_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 4 bytes with
      | None => None
      | Some (product_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (auction_id_or_order_id_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (type_value, bytes) =>
                  match decode_uint 1 bytes with
                  | None => None
                  | Some (auction_status_value, bytes) =>
                      match decode_bytes 5 bytes with
                      | None => None
                      | Some (filler_5_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (side_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (price_long_value, bytes) =>
                                  match decode_uint_le 4 bytes with
                                  | None => None
                                  | Some (size_long_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (customer_indicator_value, bytes) =>
                                          match decode_bytes 9 bytes with
                                          | None => None
                                          | Some (filler_9_value, bytes) =>
                                              match decode_uint_le 2 bytes with
                                              | None => None
                                              | Some (firm_id_value, bytes) =>
                                                  match decode_uint_le 8 bytes with
                                                  | None => None
                                                  | Some (end_time_value, bytes) =>
                                                      Some ({| product_id := product_id_value; auction_id_or_order_id := auction_id_or_order_id_value; type := type_value; auction_status := auction_status_value; filler_5 := filler_5_value; side := side_value; price_long := price_long_value; size_long := size_long_value; customer_indicator := customer_indicator_value; filler_9 := filler_9_value; firm_id := firm_id_value; end_time := end_time_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 48.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 bound_11]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint_le by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_uint_le by exact bound_10.
      rewrite decode_encode_uint_le by exact bound_11.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ComplexOrderExpositionMessage.

End BoxOptionsBinaryRetransmissionV10.
