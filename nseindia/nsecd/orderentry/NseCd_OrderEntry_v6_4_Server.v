From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * National Stock Exchange of India Ltd Order Entry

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
      - a Composite rule

    License: MIT No Attribution
  *)

Module NseCdOrderEntryV64Server.

  Module MessageHeader.

    (** MESSAGE_HEADER *)
    Record t := {
      transaction_code : N;
      log_time : N;
      alpha_char : list byte;
      trader_id : N;
      error_code : N;
      header_timestamp : N;
      time_stamp_1 : N;
      time_stamp_2 : N;
      message_length : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (transaction_code record < 256 ^ N.of_nat 2)%N /\
      (log_time record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (alpha_char record) = 2 /\
      (trader_id record < 256 ^ N.of_nat 4)%N /\
      (error_code record < 256 ^ N.of_nat 2)%N /\
      (header_timestamp record < 256 ^ N.of_nat 8)%N /\
      (time_stamp_1 record < 256 ^ N.of_nat 8)%N /\
      (time_stamp_2 record < 256 ^ N.of_nat 8)%N /\
      (message_length record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (transaction_code record) ++
      encode_uint 4 (log_time record) ++
      encode_bytes 2 (alpha_char record) ++
      encode_uint 4 (trader_id record) ++
      encode_uint 2 (error_code record) ++
      encode_uint 8 (header_timestamp record) ++
      encode_uint 8 (time_stamp_1 record) ++
      encode_uint 8 (time_stamp_2 record) ++
      encode_uint 2 (message_length record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (transaction_code_value, bytes) =>
          match decode_uint 4 bytes with
          | None => None
          | Some (log_time_value, bytes) =>
              match decode_bytes 2 bytes with
              | None => None
              | Some (alpha_char_value, bytes) =>
                  match decode_uint 4 bytes with
                  | None => None
                  | Some (trader_id_value, bytes) =>
                      match decode_uint 2 bytes with
                      | None => None
                      | Some (error_code_value, bytes) =>
                          match decode_uint 8 bytes with
                          | None => None
                          | Some (header_timestamp_value, bytes) =>
                              match decode_uint 8 bytes with
                              | None => None
                              | Some (time_stamp_1_value, bytes) =>
                                  match decode_uint 8 bytes with
                                  | None => None
                                  | Some (time_stamp_2_value, bytes) =>
                                      match decode_uint 2 bytes with
                                      | None => None
                                      | Some (message_length_value, bytes) =>
                                          Some ({| transaction_code := transaction_code_value; log_time := log_time_value; alpha_char := alpha_char_value; trader_id := trader_id_value; error_code := error_code_value; header_timestamp := header_timestamp_value; time_stamp_1 := time_stamp_1_value; time_stamp_2 := time_stamp_2_value; message_length := message_length_value |}, bytes)
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 40.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 bound_8]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      rewrite decode_encode_uint by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End MessageHeader.

  Module StMarketStatus.

    (** ST_MARKET_STATUS *)
    Record t := {
      normal : N;
      oddlot : N;
      spot : N;
      auction : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (normal record < 256 ^ N.of_nat 2)%N /\
      (oddlot record < 256 ^ N.of_nat 2)%N /\
      (spot record < 256 ^ N.of_nat 2)%N /\
      (auction record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (normal record) ++
      encode_uint 2 (oddlot record) ++
      encode_uint 2 (spot record) ++
      encode_uint 2 (auction record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (normal_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (oddlot_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (spot_value, bytes) =>
                  match decode_uint 2 bytes with
                  | None => None
                  | Some (auction_value, bytes) =>
                      Some ({| normal := normal_value; oddlot := oddlot_value; spot := spot_value; auction := auction_value |}, bytes)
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

  End StMarketStatus.

  Module StExMarketStatus.

    (** ST_EX_MARKET_STATUS *)
    Record t := {
      normal : N;
      oddlot : N;
      spot : N;
      auction : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (normal record < 256 ^ N.of_nat 2)%N /\
      (oddlot record < 256 ^ N.of_nat 2)%N /\
      (spot record < 256 ^ N.of_nat 2)%N /\
      (auction record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (normal record) ++
      encode_uint 2 (oddlot record) ++
      encode_uint 2 (spot record) ++
      encode_uint 2 (auction record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (normal_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (oddlot_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (spot_value, bytes) =>
                  match decode_uint 2 bytes with
                  | None => None
                  | Some (auction_value, bytes) =>
                      Some ({| normal := normal_value; oddlot := oddlot_value; spot := spot_value; auction := auction_value |}, bytes)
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

  End StExMarketStatus.

  Module StPlMarketStatus.

    (** ST_PL_MARKET_STATUS *)
    Record t := {
      normal : N;
      oddlot : N;
      spot : N;
      auction : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (normal record < 256 ^ N.of_nat 2)%N /\
      (oddlot record < 256 ^ N.of_nat 2)%N /\
      (spot record < 256 ^ N.of_nat 2)%N /\
      (auction record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (normal record) ++
      encode_uint 2 (oddlot record) ++
      encode_uint 2 (spot record) ++
      encode_uint 2 (auction record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (normal_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (oddlot_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (spot_value, bytes) =>
                  match decode_uint 2 bytes with
                  | None => None
                  | Some (auction_value, bytes) =>
                      Some ({| normal := normal_value; oddlot := oddlot_value; spot := spot_value; auction := auction_value |}, bytes)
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

  End StPlMarketStatus.

  Module OpenOrderReportMessage.

    (** 1821 MS_RP_HDR 108 I, carried in the MS_RP_HDR structure *)
    Record t := {
      message_type : list byte;
      report_date : N;
      user_type : N;
      broker_id : list byte;
      firm_name : list byte;
      trader_number : N;
      trader_name : list byte;
      reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      (report_date record < 256 ^ N.of_nat 4)%N /\
      (user_type record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (broker_id record) = 5 /\
      Datatypes.length (firm_name record) = 25 /\
      (trader_number record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trader_name record) = 26 /\
      Datatypes.length (reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_uint 4 (report_date record) ++
      encode_uint 2 (user_type record) ++
      encode_bytes 5 (broker_id record) ++
      encode_bytes 25 (firm_name record) ++
      encode_uint 4 (trader_number record) ++
      encode_bytes 26 (trader_name record) ++
      encode_bytes 1 (reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_uint 4 bytes with
          | None => None
          | Some (report_date_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (user_type_value, bytes) =>
                  match decode_bytes 5 bytes with
                  | None => None
                  | Some (broker_id_value, bytes) =>
                      match decode_bytes 25 bytes with
                      | None => None
                      | Some (firm_name_value, bytes) =>
                          match decode_uint 4 bytes with
                          | None => None
                          | Some (trader_number_value, bytes) =>
                              match decode_bytes 26 bytes with
                              | None => None
                              | Some (trader_name_value, bytes) =>
                                  match decode_bytes 1 bytes with
                                  | None => None
                                  | Some (reserved_1_value, bytes) =>
                                      Some ({| message_type := message_type_value; report_date := report_date_value; user_type := user_type_value; broker_id := broker_id_value; firm_name := firm_name_value; trader_number := trader_number_value; trader_name := trader_name_value; reserved_1 := reserved_1_value |}, bytes)
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 68.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 bound_7]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End OpenOrderReportMessage.

  Module SpreadOrderLogReportMessage.

    (** 1992 MS_RP_HDR 108 I, carried in the MS_RP_HDR structure *)
    Record t := {
      message_type : list byte;
      report_date : N;
      user_type : N;
      broker_id : list byte;
      firm_name : list byte;
      trader_number : N;
      trader_name : list byte;
      reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      (report_date record < 256 ^ N.of_nat 4)%N /\
      (user_type record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (broker_id record) = 5 /\
      Datatypes.length (firm_name record) = 25 /\
      (trader_number record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trader_name record) = 26 /\
      Datatypes.length (reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_uint 4 (report_date record) ++
      encode_uint 2 (user_type record) ++
      encode_bytes 5 (broker_id record) ++
      encode_bytes 25 (firm_name record) ++
      encode_uint 4 (trader_number record) ++
      encode_bytes 26 (trader_name record) ++
      encode_bytes 1 (reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_uint 4 bytes with
          | None => None
          | Some (report_date_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (user_type_value, bytes) =>
                  match decode_bytes 5 bytes with
                  | None => None
                  | Some (broker_id_value, bytes) =>
                      match decode_bytes 25 bytes with
                      | None => None
                      | Some (firm_name_value, bytes) =>
                          match decode_uint 4 bytes with
                          | None => None
                          | Some (trader_number_value, bytes) =>
                              match decode_bytes 26 bytes with
                              | None => None
                              | Some (trader_name_value, bytes) =>
                                  match decode_bytes 1 bytes with
                                  | None => None
                                  | Some (reserved_1_value, bytes) =>
                                      Some ({| message_type := message_type_value; report_date := report_date_value; user_type := user_type_value; broker_id := broker_id_value; firm_name := firm_name_value; trader_number := trader_number_value; trader_name := trader_name_value; reserved_1 := reserved_1_value |}, bytes)
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 68.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 bound_7]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End SpreadOrderLogReportMessage.

  Module SpreadTradeReportMessage.

    (** 1993 MS_RP_HDR 108 I, carried in the MS_RP_HDR structure *)
    Record t := {
      message_type : list byte;
      report_date : N;
      user_type : N;
      broker_id : list byte;
      firm_name : list byte;
      trader_number : N;
      trader_name : list byte;
      reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_type record) = 1 /\
      (report_date record < 256 ^ N.of_nat 4)%N /\
      (user_type record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (broker_id record) = 5 /\
      Datatypes.length (firm_name record) = 25 /\
      (trader_number record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trader_name record) = 26 /\
      Datatypes.length (reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (message_type record) ++
      encode_uint 4 (report_date record) ++
      encode_uint 2 (user_type record) ++
      encode_bytes 5 (broker_id record) ++
      encode_bytes 25 (firm_name record) ++
      encode_uint 4 (trader_number record) ++
      encode_bytes 26 (trader_name record) ++
      encode_bytes 1 (reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (message_type_value, bytes) =>
          match decode_uint 4 bytes with
          | None => None
          | Some (report_date_value, bytes) =>
              match decode_uint 2 bytes with
              | None => None
              | Some (user_type_value, bytes) =>
                  match decode_bytes 5 bytes with
                  | None => None
                  | Some (broker_id_value, bytes) =>
                      match decode_bytes 25 bytes with
                      | None => None
                      | Some (firm_name_value, bytes) =>
                          match decode_uint 4 bytes with
                          | None => None
                          | Some (trader_number_value, bytes) =>
                              match decode_bytes 26 bytes with
                              | None => None
                              | Some (trader_name_value, bytes) =>
                                  match decode_bytes 1 bytes with
                                  | None => None
                                  | Some (reserved_1_value, bytes) =>
                                      Some ({| message_type := message_type_value; report_date := report_date_value; user_type := user_type_value; broker_id := broker_id_value; firm_name := firm_name_value; trader_number := trader_number_value; trader_name := trader_name_value; reserved_1 := reserved_1_value |}, bytes)
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 68.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 bound_7]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End SpreadTradeReportMessage.

  Module ContractDesc.

    (** CONTRACT_DESC *)
    Record t := {
      instrument_name : list byte;
      symbol : list byte;
      expiry_date : N;
      strike_price : N;
      option_type : list byte;
      ca_level : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (instrument_name record) = 6 /\
      Datatypes.length (symbol record) = 10 /\
      (expiry_date record < 256 ^ N.of_nat 4)%N /\
      (strike_price record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (option_type record) = 2 /\
      (ca_level record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 6 (instrument_name record) ++
      encode_bytes 10 (symbol record) ++
      encode_uint 4 (expiry_date record) ++
      encode_uint 4 (strike_price record) ++
      encode_bytes 2 (option_type record) ++
      encode_uint 2 (ca_level record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 6 bytes with
      | None => None
      | Some (instrument_name_value, bytes) =>
          match decode_bytes 10 bytes with
          | None => None
          | Some (symbol_value, bytes) =>
              match decode_uint 4 bytes with
              | None => None
              | Some (expiry_date_value, bytes) =>
                  match decode_uint 4 bytes with
                  | None => None
                  | Some (strike_price_value, bytes) =>
                      match decode_bytes 2 bytes with
                      | None => None
                      | Some (option_type_value, bytes) =>
                          match decode_uint 2 bytes with
                          | None => None
                          | Some (ca_level_value, bytes) =>
                              Some ({| instrument_name := instrument_name_value; symbol := symbol_value; expiry_date := expiry_date_value; strike_price := strike_price_value; option_type := option_type_value; ca_level := ca_level_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 28.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 bound_5]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ContractDesc.

  Module TradeErrorMessage.

    (** 2223 MS_TRADE_INQ_DATA 234 I, carried in the MS_TRADE_INQ_DATA structure *)
    Record t := {
      token_no : N;
      contract_desc : ContractDesc.t;
      fill_number : N;
      fill_quantity : N;
      fill_price : N;
      mkt_type : list byte;
      buy_open_close : list byte;
      reserved_4 : list byte;
      buy_broker_id : list byte;
      sell_broker_id : list byte;
      trader_id : N;
      requested_by : list byte;
      sell_open_close : list byte;
      buy_account_number : list byte;
      sell_account_number : list byte;
      reserved_24 : list byte;
      reserved_2 : list byte;
      second_reserved_2 : list byte;
      buy_pan : list byte;
      sell_pan : list byte;
      reserved_60 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (token_no record < 256 ^ N.of_nat 4)%N /\
      ContractDesc.bounded (contract_desc record) /\
      (fill_number record < 256 ^ N.of_nat 4)%N /\
      (fill_quantity record < 256 ^ N.of_nat 4)%N /\
      (fill_price record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (mkt_type record) = 1 /\
      Datatypes.length (buy_open_close record) = 1 /\
      Datatypes.length (reserved_4 record) = 4 /\
      Datatypes.length (buy_broker_id record) = 5 /\
      Datatypes.length (sell_broker_id record) = 5 /\
      (trader_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (requested_by record) = 1 /\
      Datatypes.length (sell_open_close record) = 1 /\
      Datatypes.length (buy_account_number record) = 10 /\
      Datatypes.length (sell_account_number record) = 10 /\
      Datatypes.length (reserved_24 record) = 24 /\
      Datatypes.length (reserved_2 record) = 2 /\
      Datatypes.length (second_reserved_2 record) = 2 /\
      Datatypes.length (buy_pan record) = 10 /\
      Datatypes.length (sell_pan record) = 10 /\
      Datatypes.length (reserved_60 record) = 60.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (token_no record) ++
      ContractDesc.encode (contract_desc record) ++
      encode_uint 4 (fill_number record) ++
      encode_uint 4 (fill_quantity record) ++
      encode_uint 4 (fill_price record) ++
      encode_bytes 1 (mkt_type record) ++
      encode_bytes 1 (buy_open_close record) ++
      encode_bytes 4 (reserved_4 record) ++
      encode_bytes 5 (buy_broker_id record) ++
      encode_bytes 5 (sell_broker_id record) ++
      encode_uint 4 (trader_id record) ++
      encode_bytes 1 (requested_by record) ++
      encode_bytes 1 (sell_open_close record) ++
      encode_bytes 10 (buy_account_number record) ++
      encode_bytes 10 (sell_account_number record) ++
      encode_bytes 24 (reserved_24 record) ++
      encode_bytes 2 (reserved_2 record) ++
      encode_bytes 2 (second_reserved_2 record) ++
      encode_bytes 10 (buy_pan record) ++
      encode_bytes 10 (sell_pan record) ++
      encode_bytes 60 (reserved_60 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (token_no_value, bytes) =>
          match ContractDesc.decode bytes with
          | None => None
          | Some (contract_desc_value, bytes) =>
              match decode_uint 4 bytes with
              | None => None
              | Some (fill_number_value, bytes) =>
                  match decode_uint 4 bytes with
                  | None => None
                  | Some (fill_quantity_value, bytes) =>
                      match decode_uint 4 bytes with
                      | None => None
                      | Some (fill_price_value, bytes) =>
                          match decode_bytes 1 bytes with
                          | None => None
                          | Some (mkt_type_value, bytes) =>
                              match decode_bytes 1 bytes with
                              | None => None
                              | Some (buy_open_close_value, bytes) =>
                                  match decode_bytes 4 bytes with
                                  | None => None
                                  | Some (reserved_4_value, bytes) =>
                                      match decode_bytes 5 bytes with
                                      | None => None
                                      | Some (buy_broker_id_value, bytes) =>
                                          match decode_bytes 5 bytes with
                                          | None => None
                                          | Some (sell_broker_id_value, bytes) =>
                                              match decode_uint 4 bytes with
                                              | None => None
                                              | Some (trader_id_value, bytes) =>
                                                  match decode_bytes 1 bytes with
                                                  | None => None
                                                  | Some (requested_by_value, bytes) =>
                                                      match decode_bytes 1 bytes with
                                                      | None => None
                                                      | Some (sell_open_close_value, bytes) =>
                                                          match decode_bytes 10 bytes with
                                                          | None => None
                                                          | Some (buy_account_number_value, bytes) =>
                                                              match decode_bytes 10 bytes with
                                                              | None => None
                                                              | Some (sell_account_number_value, bytes) =>
                                                                  match decode_bytes 24 bytes with
                                                                  | None => None
                                                                  | Some (reserved_24_value, bytes) =>
                                                                      match decode_bytes 2 bytes with
                                                                      | None => None
                                                                      | Some (reserved_2_value, bytes) =>
                                                                          match decode_bytes 2 bytes with
                                                                          | None => None
                                                                          | Some (second_reserved_2_value, bytes) =>
                                                                              match decode_bytes 10 bytes with
                                                                              | None => None
                                                                              | Some (buy_pan_value, bytes) =>
                                                                                  match decode_bytes 10 bytes with
                                                                                  | None => None
                                                                                  | Some (sell_pan_value, bytes) =>
                                                                                      match decode_bytes 60 bytes with
                                                                                      | None => None
                                                                                      | Some (reserved_60_value, bytes) =>
                                                                                          Some ({| token_no := token_no_value; contract_desc := contract_desc_value; fill_number := fill_number_value; fill_quantity := fill_quantity_value; fill_price := fill_price_value; mkt_type := mkt_type_value; buy_open_close := buy_open_close_value; reserved_4 := reserved_4_value; buy_broker_id := buy_broker_id_value; sell_broker_id := sell_broker_id_value; trader_id := trader_id_value; requested_by := requested_by_value; sell_open_close := sell_open_close_value; buy_account_number := buy_account_number_value; sell_account_number := sell_account_number_value; reserved_24 := reserved_24_value; reserved_2 := reserved_2_value; second_reserved_2 := second_reserved_2_value; buy_pan := buy_pan_value; sell_pan := sell_pan_value; reserved_60 := reserved_60_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 194.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !ContractDesc.encode_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 [bound_17 [bound_18 [bound_19 bound_20]]]]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite ContractDesc.decode_encode by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_bytes by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_uint by exact bound_10.
      rewrite decode_encode_bytes by exact bound_11.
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
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec) | apply ContractDesc.eq_dec]. Defined.

  End TradeErrorMessage.

  Module TradeCancelOutMessage.

    (** 5441 MS_TRADE_INQ_DATA 234 I, carried in the MS_TRADE_INQ_DATA structure *)
    Record t := {
      token_no : N;
      contract_desc : ContractDesc.t;
      fill_number : N;
      fill_quantity : N;
      fill_price : N;
      mkt_type : list byte;
      buy_open_close : list byte;
      reserved_4 : list byte;
      buy_broker_id : list byte;
      sell_broker_id : list byte;
      trader_id : N;
      requested_by : list byte;
      sell_open_close : list byte;
      buy_account_number : list byte;
      sell_account_number : list byte;
      reserved_24 : list byte;
      reserved_2 : list byte;
      second_reserved_2 : list byte;
      buy_pan : list byte;
      sell_pan : list byte;
      reserved_60 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (token_no record < 256 ^ N.of_nat 4)%N /\
      ContractDesc.bounded (contract_desc record) /\
      (fill_number record < 256 ^ N.of_nat 4)%N /\
      (fill_quantity record < 256 ^ N.of_nat 4)%N /\
      (fill_price record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (mkt_type record) = 1 /\
      Datatypes.length (buy_open_close record) = 1 /\
      Datatypes.length (reserved_4 record) = 4 /\
      Datatypes.length (buy_broker_id record) = 5 /\
      Datatypes.length (sell_broker_id record) = 5 /\
      (trader_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (requested_by record) = 1 /\
      Datatypes.length (sell_open_close record) = 1 /\
      Datatypes.length (buy_account_number record) = 10 /\
      Datatypes.length (sell_account_number record) = 10 /\
      Datatypes.length (reserved_24 record) = 24 /\
      Datatypes.length (reserved_2 record) = 2 /\
      Datatypes.length (second_reserved_2 record) = 2 /\
      Datatypes.length (buy_pan record) = 10 /\
      Datatypes.length (sell_pan record) = 10 /\
      Datatypes.length (reserved_60 record) = 60.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (token_no record) ++
      ContractDesc.encode (contract_desc record) ++
      encode_uint 4 (fill_number record) ++
      encode_uint 4 (fill_quantity record) ++
      encode_uint 4 (fill_price record) ++
      encode_bytes 1 (mkt_type record) ++
      encode_bytes 1 (buy_open_close record) ++
      encode_bytes 4 (reserved_4 record) ++
      encode_bytes 5 (buy_broker_id record) ++
      encode_bytes 5 (sell_broker_id record) ++
      encode_uint 4 (trader_id record) ++
      encode_bytes 1 (requested_by record) ++
      encode_bytes 1 (sell_open_close record) ++
      encode_bytes 10 (buy_account_number record) ++
      encode_bytes 10 (sell_account_number record) ++
      encode_bytes 24 (reserved_24 record) ++
      encode_bytes 2 (reserved_2 record) ++
      encode_bytes 2 (second_reserved_2 record) ++
      encode_bytes 10 (buy_pan record) ++
      encode_bytes 10 (sell_pan record) ++
      encode_bytes 60 (reserved_60 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (token_no_value, bytes) =>
          match ContractDesc.decode bytes with
          | None => None
          | Some (contract_desc_value, bytes) =>
              match decode_uint 4 bytes with
              | None => None
              | Some (fill_number_value, bytes) =>
                  match decode_uint 4 bytes with
                  | None => None
                  | Some (fill_quantity_value, bytes) =>
                      match decode_uint 4 bytes with
                      | None => None
                      | Some (fill_price_value, bytes) =>
                          match decode_bytes 1 bytes with
                          | None => None
                          | Some (mkt_type_value, bytes) =>
                              match decode_bytes 1 bytes with
                              | None => None
                              | Some (buy_open_close_value, bytes) =>
                                  match decode_bytes 4 bytes with
                                  | None => None
                                  | Some (reserved_4_value, bytes) =>
                                      match decode_bytes 5 bytes with
                                      | None => None
                                      | Some (buy_broker_id_value, bytes) =>
                                          match decode_bytes 5 bytes with
                                          | None => None
                                          | Some (sell_broker_id_value, bytes) =>
                                              match decode_uint 4 bytes with
                                              | None => None
                                              | Some (trader_id_value, bytes) =>
                                                  match decode_bytes 1 bytes with
                                                  | None => None
                                                  | Some (requested_by_value, bytes) =>
                                                      match decode_bytes 1 bytes with
                                                      | None => None
                                                      | Some (sell_open_close_value, bytes) =>
                                                          match decode_bytes 10 bytes with
                                                          | None => None
                                                          | Some (buy_account_number_value, bytes) =>
                                                              match decode_bytes 10 bytes with
                                                              | None => None
                                                              | Some (sell_account_number_value, bytes) =>
                                                                  match decode_bytes 24 bytes with
                                                                  | None => None
                                                                  | Some (reserved_24_value, bytes) =>
                                                                      match decode_bytes 2 bytes with
                                                                      | None => None
                                                                      | Some (reserved_2_value, bytes) =>
                                                                          match decode_bytes 2 bytes with
                                                                          | None => None
                                                                          | Some (second_reserved_2_value, bytes) =>
                                                                              match decode_bytes 10 bytes with
                                                                              | None => None
                                                                              | Some (buy_pan_value, bytes) =>
                                                                                  match decode_bytes 10 bytes with
                                                                                  | None => None
                                                                                  | Some (sell_pan_value, bytes) =>
                                                                                      match decode_bytes 60 bytes with
                                                                                      | None => None
                                                                                      | Some (reserved_60_value, bytes) =>
                                                                                          Some ({| token_no := token_no_value; contract_desc := contract_desc_value; fill_number := fill_number_value; fill_quantity := fill_quantity_value; fill_price := fill_price_value; mkt_type := mkt_type_value; buy_open_close := buy_open_close_value; reserved_4 := reserved_4_value; buy_broker_id := buy_broker_id_value; sell_broker_id := sell_broker_id_value; trader_id := trader_id_value; requested_by := requested_by_value; sell_open_close := sell_open_close_value; buy_account_number := buy_account_number_value; sell_account_number := sell_account_number_value; reserved_24 := reserved_24_value; reserved_2 := reserved_2_value; second_reserved_2 := second_reserved_2_value; buy_pan := buy_pan_value; sell_pan := sell_pan_value; reserved_60 := reserved_60_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 194.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !ContractDesc.encode_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 [bound_17 [bound_18 [bound_19 bound_20]]]]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite ContractDesc.decode_encode by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_bytes by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_uint by exact bound_10.
      rewrite decode_encode_bytes by exact bound_11.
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
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec) | apply ContractDesc.eq_dec]. Defined.

  End TradeCancelOutMessage.

  Module SignOffRequestOutMessage.

    (** 2321 SIGNOFF_OUT 190 I, carried in the SIGNOFF_OUT structure *)
    Record t := {
      user_id : N;
      reserved_145 : list byte;
      reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (reserved_145 record) = 145 /\
      Datatypes.length (reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 145 (reserved_145 record) ++
      encode_bytes 1 (reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 145 bytes with
          | None => None
          | Some (reserved_145_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (reserved_1_value, bytes) =>
                  Some ({| user_id := user_id_value; reserved_145 := reserved_145_value; reserved_1 := reserved_1_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 150.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End SignOffRequestOutMessage.

  Module ErrorResponseOutMessage.

    (** 2302 MS_ERROR_RESPONSE 182 I, carried in the MS_ERROR_RESPONSE structure *)
    Record t := {
      key : list byte;
      error_message : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (key record) = 14 /\
      Datatypes.length (error_message record) = 128.

    Definition encode (record : t) : list byte :=
      encode_bytes 14 (key record) ++
      encode_bytes 128 (error_message record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 14 bytes with
      | None => None
      | Some (key_value, bytes) =>
          match decode_bytes 128 bytes with
          | None => None
          | Some (error_message_value, bytes) =>
              Some ({| key := key_value; error_message := error_message_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 142.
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

  End ErrorResponseOutMessage.

  Module GrResponseMessage.

    (** 2401 MS_GR_RESPONSE 124 I, carried in the MS_GR_RESPONSE structure *)
    Record t := {
      box_id : N;
      broker_id : list byte;
      filler : list byte;
      ip_address : list byte;
      port : N;
      session_key : list byte;
      cryptographic_key : list byte;
      cryptographic_iv : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (box_id record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (broker_id record) = 5 /\
      Datatypes.length (filler record) = 1 /\
      Datatypes.length (ip_address record) = 16 /\
      (port record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (session_key record) = 8 /\
      Datatypes.length (cryptographic_key record) = 32 /\
      Datatypes.length (cryptographic_iv record) = 16.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (box_id record) ++
      encode_bytes 5 (broker_id record) ++
      encode_bytes 1 (filler record) ++
      encode_bytes 16 (ip_address record) ++
      encode_uint 4 (port record) ++
      encode_bytes 8 (session_key record) ++
      encode_bytes 32 (cryptographic_key record) ++
      encode_bytes 16 (cryptographic_iv record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (box_id_value, bytes) =>
          match decode_bytes 5 bytes with
          | None => None
          | Some (broker_id_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (filler_value, bytes) =>
                  match decode_bytes 16 bytes with
                  | None => None
                  | Some (ip_address_value, bytes) =>
                      match decode_uint 4 bytes with
                      | None => None
                      | Some (port_value, bytes) =>
                          match decode_bytes 8 bytes with
                          | None => None
                          | Some (session_key_value, bytes) =>
                              match decode_bytes 32 bytes with
                              | None => None
                              | Some (cryptographic_key_value, bytes) =>
                                  match decode_bytes 16 bytes with
                                  | None => None
                                  | Some (cryptographic_iv_value, bytes) =>
                                      Some ({| box_id := box_id_value; broker_id := broker_id_value; filler := filler_value; ip_address := ip_address_value; port := port_value; session_key := session_key_value; cryptographic_key := cryptographic_key_value; cryptographic_iv := cryptographic_iv_value |}, bytes)
                                  end
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 84.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 bound_7]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End GrResponseMessage.

  Module UserAddrUnlockConfirmOutMessage.

    (** User Addr Unlock Confirm Out, carried in the USER_ADDR_UNLOCK_CONFIRM_FO structure *)
    Record t := {
      user_id : N;
      reserved_36 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (reserved_36 record) = 36.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 36 (reserved_36 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 36 bytes with
          | None => None
          | Some (reserved_36_value, bytes) =>
              Some ({| user_id := user_id_value; reserved_36 := reserved_36_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 40.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End UserAddrUnlockConfirmOutMessage.

  Module UserAddrUnlockApproveOutMessage.

    (** User Addr Unlock Approve Out, carried in the USER_ADDR_UNLOCK_APPROVE_FO structure *)
    Record t := {
      user_id : N;
      reserved_36 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (reserved_36 record) = 36.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 36 (reserved_36 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 36 bytes with
          | None => None
          | Some (reserved_36_value, bytes) =>
              Some ({| user_id := user_id_value; reserved_36 := reserved_36_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 40.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End UserAddrUnlockApproveOutMessage.

  Module UserAddrUnlockRejectOMessage.

    (** 5484 USER_ADDR_UNLOCK_APPROVE 76 I, carried in the USER_ADDR_UNLOCK_APPROVE_FO structure *)
    Record t := {
      user_id : N;
      reserved_36 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (reserved_36 record) = 36.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 36 (reserved_36 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 36 bytes with
          | None => None
          | Some (reserved_36_value, bytes) =>
              Some ({| user_id := user_id_value; reserved_36 := reserved_36_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 40.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End UserAddrUnlockRejectOMessage.

  Module ResetUserPasswordOutMessage.

    (** 5741 RESET_USER_PASSWORD_IN_F 58 I O, carried in the RESET_USER_PASSWORD_IN_FO structure *)
    Record t := {
      user_id : N;
      reserved_14 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (reserved_14 record) = 14.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 14 (reserved_14 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 14 bytes with
          | None => None
          | Some (reserved_14_value, bytes) =>
              Some ({| user_id := user_id_value; reserved_14 := reserved_14_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 18.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ResetUserPasswordOutMessage.

  Module ColUserStatusChangeOutMessage.

    (** Col User Status Change Out, carried in the COL_USER_STATUS_CHANGE_RESP structure *)
    Record t := {
      user_id : N;
      col_user_bit : list byte;
      reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (col_user_bit record) = 1 /\
      Datatypes.length (reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 1 (col_user_bit record) ++
      encode_bytes 1 (reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (col_user_bit_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (reserved_1_value, bytes) =>
                  Some ({| user_id := user_id_value; col_user_bit := col_user_bit_value; reserved_1 := reserved_1_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 6.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ColUserStatusChangeOutMessage.

  Module BcastContMsgMessage.

    (** 5294 MS_BCAST_CONT_MESSAGE 244 B, carried in the MS_BCAST_CONT_MESSAGE structure *)
    Record t := {
      stream_number : N;
      status : N;
      reserved_200 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (stream_number record < 256 ^ N.of_nat 2)%N /\
      (status record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (reserved_200 record) = 200.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (stream_number record) ++
      encode_uint 2 (status record) ++
      encode_bytes 200 (reserved_200 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (stream_number_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (status_value, bytes) =>
              match decode_bytes 200 bytes with
              | None => None
              | Some (reserved_200_value, bytes) =>
                  Some ({| stream_number := stream_number_value; status := status_value; reserved_200 := reserved_200_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 204.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End BcastContMsgMessage.

  Module CtrlMsgToTraderMessage.

    (** 5295 MS_TRADER_INT_MSG 290 B, carried in the MS_TRADER_INT_MSG structure *)
    Record t := {
      trader_id : N;
      action_code : list byte;
      reserved_1 : list byte;
      broad_cast_message_length : N;
      broad_cast_message : list byte;
      second_reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (trader_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (action_code record) = 3 /\
      Datatypes.length (reserved_1 record) = 1 /\
      (broad_cast_message_length record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (broad_cast_message record) = 239 /\
      Datatypes.length (second_reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (trader_id record) ++
      encode_bytes 3 (action_code record) ++
      encode_bytes 1 (reserved_1 record) ++
      encode_uint 2 (broad_cast_message_length record) ++
      encode_bytes 239 (broad_cast_message record) ++
      encode_bytes 1 (second_reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (trader_id_value, bytes) =>
          match decode_bytes 3 bytes with
          | None => None
          | Some (action_code_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (reserved_1_value, bytes) =>
                  match decode_uint 2 bytes with
                  | None => None
                  | Some (broad_cast_message_length_value, bytes) =>
                      match decode_bytes 239 bytes with
                      | None => None
                      | Some (broad_cast_message_value, bytes) =>
                          match decode_bytes 1 bytes with
                          | None => None
                          | Some (second_reserved_1_value, bytes) =>
                              Some ({| trader_id := trader_id_value; action_code := action_code_value; reserved_1 := reserved_1_value; broad_cast_message_length := broad_cast_message_length_value; broad_cast_message := broad_cast_message_value; second_reserved_1 := second_reserved_1_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 250.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 bound_5]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End CtrlMsgToTraderMessage.

  Module UserTrdModCxlStatusChgOutMessage.

    (** 5739 USER_TRD_MOD/CXL_STATUS_CHG_RESP 46 I, carried in the USER_TRD_MOD/CXL_STATUS_CHG_RESP structure *)
    Record t := {
      user_id : N;
      trd_mod_cxl_bit : list byte;
      reserved_1 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (user_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (trd_mod_cxl_bit record) = 1 /\
      Datatypes.length (reserved_1 record) = 1.

    Definition encode (record : t) : list byte :=
      encode_uint 4 (user_id record) ++
      encode_bytes 1 (trd_mod_cxl_bit record) ++
      encode_bytes 1 (reserved_1 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 4 bytes with
      | None => None
      | Some (user_id_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (trd_mod_cxl_bit_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (reserved_1_value, bytes) =>
                  Some ({| user_id := user_id_value; trd_mod_cxl_bit := trd_mod_cxl_bit_value; reserved_1 := reserved_1_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 6.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End UserTrdModCxlStatusChgOutMessage.

  Module UpdateLocaldbHeaderMessage.

    (** 7307 UPDATE_LDB_HEADER 42 I, carried in the UPDATE_LDB_HEADER structure *)
    Record t := {
      reserved_2 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (reserved_2 record) = 2.

    Definition encode (record : t) : list byte :=
      encode_bytes 2 (reserved_2 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 2 bytes with
      | None => None
      | Some (reserved_2_value, bytes) =>
          Some ({| reserved_2 := reserved_2_value |}, bytes)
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

  End UpdateLocaldbHeaderMessage.

  Module UpdateLocaldbTrailerMessage.

    (** 7308 UPDATE_LDB_HEADER 42 I, carried in the UPDATE_LOCALDB_TRAILER structure *)
    Record t := {
      reserved_2 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (reserved_2 record) = 2.

    Definition encode (record : t) : list byte :=
      encode_bytes 2 (reserved_2 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 2 bytes with
      | None => None
      | Some (reserved_2_value, bytes) =>
          Some ({| reserved_2 := reserved_2_value |}, bytes)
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

  End UpdateLocaldbTrailerMessage.

  Module AssetDetails.

    (** ASSET_DETAILS *)
    Record t := {
      asset_name : list byte;
      precision : list byte;
      reserved_1 : list byte;
      volatility : N;
      token : N;
      multiplier : N;
      foreign_interest_rate : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (asset_name record) = 10 /\
      Datatypes.length (precision record) = 1 /\
      Datatypes.length (reserved_1 record) = 1 /\
      (volatility record < 256 ^ N.of_nat 4)%N /\
      (token record < 256 ^ N.of_nat 4)%N /\
      (multiplier record < 256 ^ N.of_nat 4)%N /\
      (foreign_interest_rate record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 10 (asset_name record) ++
      encode_bytes 1 (precision record) ++
      encode_bytes 1 (reserved_1 record) ++
      encode_uint 4 (volatility record) ++
      encode_uint 4 (token record) ++
      encode_uint 4 (multiplier record) ++
      encode_uint 2 (foreign_interest_rate record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 10 bytes with
      | None => None
      | Some (asset_name_value, bytes) =>
          match decode_bytes 1 bytes with
          | None => None
          | Some (precision_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (reserved_1_value, bytes) =>
                  match decode_uint 4 bytes with
                  | None => None
                  | Some (volatility_value, bytes) =>
                      match decode_uint 4 bytes with
                      | None => None
                      | Some (token_value, bytes) =>
                          match decode_uint 4 bytes with
                          | None => None
                          | Some (multiplier_value, bytes) =>
                              match decode_uint 2 bytes with
                              | None => None
                              | Some (foreign_interest_rate_value, bytes) =>
                                  Some ({| asset_name := asset_name_value; precision := precision_value; reserved_1 := reserved_1_value; volatility := volatility_value; token := token_value; multiplier := multiplier_value; foreign_interest_rate := foreign_interest_rate_value |}, bytes)
                              end
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 26.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 bound_6]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End AssetDetails.

  Module BcastAssetMstrChgMessage.

    (** Bcast Asset Mstr Chg, carried in the MS_DOWNLOAD_ASSET structure *)
    Record t := {
      no_of_records : N;
      asset_details : AssetDetails.t;
      reserved_364 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (no_of_records record < 256 ^ N.of_nat 2)%N /\
      AssetDetails.bounded (asset_details record) /\
      Datatypes.length (reserved_364 record) = 364.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (no_of_records record) ++
      AssetDetails.encode (asset_details record) ++
      encode_bytes 364 (reserved_364 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (no_of_records_value, bytes) =>
          match AssetDetails.decode bytes with
          | None => None
          | Some (asset_details_value, bytes) =>
              match decode_bytes 364 bytes with
              | None => None
              | Some (reserved_364_value, bytes) =>
                  Some ({| no_of_records := no_of_records_value; asset_details := asset_details_value; reserved_364 := reserved_364_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 392.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !AssetDetails.encode_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite AssetDetails.decode_encode by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec) | apply AssetDetails.eq_dec]. Defined.

  End BcastAssetMstrChgMessage.

  Module BoxSignOnRequestOutMessage.

    (** 23001 MS_BOX_SIGN_ON_REQUEST_O 54 I UT, carried in the MS_BOX_SIGN_ON_REQUEST_OUT structure *)
    Record t := {
      box_id : N;
      reserved_10 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (box_id record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (reserved_10 record) = 10.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (box_id record) ++
      encode_bytes 10 (reserved_10 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (box_id_value, bytes) =>
          match decode_bytes 10 bytes with
          | None => None
          | Some (reserved_10_value, bytes) =>
              Some ({| box_id := box_id_value; reserved_10 := reserved_10_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 12.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 bound_1].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End BoxSignOnRequestOutMessage.

  Module BoxSignOffMessage.

    (** 20322 MS_BOX_SIGN_OFF 42 I, carried in the MS_BOX_SIGN_OFF structure *)
    Record t := {
      box_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (box_id record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (box_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (box_id_value, bytes) =>
          Some ({| box_id := box_id_value |}, bytes)
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 2.
    Proof.
      intros record. unfold encode.
      rewrite !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      unfold decode, encode.
      rewrite decode_encode_uint by exact bound.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End BoxSignOffMessage.

  Module SecureBoxRegistrationReMessage.

    (** 23008 MS_SECURE_BOX_REGISTRATI 42 I, carried in the MS_SECURE_BOX_REGISTRATION_REQUEST_IN structure *)
    Record t := {
      box_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (box_id record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (box_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (box_id_value, bytes) =>
          Some ({| box_id := box_id_value |}, bytes)
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 2.
    Proof.
      intros record. unfold encode.
      rewrite !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      unfold decode, encode.
      rewrite decode_encode_uint by exact bound.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SecureBoxRegistrationReMessage.

  Module BcastFailoverContMsgMessage.

    (** 29024 MS_BCAST_CONT_MESSAGE 244 B/I, carried in the MS_BCAST_CONT_MESSAGE structure *)
    Record t := {
      stream_number : N;
      status : N;
      reserved_200 : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (stream_number record < 256 ^ N.of_nat 2)%N /\
      (status record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (reserved_200 record) = 200.

    Definition encode (record : t) : list byte :=
      encode_uint 2 (stream_number record) ++
      encode_uint 2 (status record) ++
      encode_bytes 200 (reserved_200 record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 2 bytes with
      | None => None
      | Some (stream_number_value, bytes) =>
          match decode_uint 2 bytes with
          | None => None
          | Some (status_value, bytes) =>
              match decode_bytes 200 bytes with
              | None => None
              | Some (reserved_200_value, bytes) =>
                  Some ({| stream_number := stream_number_value; status := status_value; reserved_200 := reserved_200_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 204.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End BcastFailoverContMsgMessage.

End NseCdOrderEntryV64Server.
