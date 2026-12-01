From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Euronext Stream Pro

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
      - a field read in bits
      - a Conversion rule
      - a block whose stated length holds more than its fields
      - a run counted by a field

    License: MIT No Attribution
  *)

Module EuronextOptiqStreamProV667.

  Module MessageHeader.

    (** Optiq Sbe message header — message identifiers and length of message root *)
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

  End MessageHeader.

  Module StartOfDayMessage.

    (** StartOfDayMessage *)
    Record t := {
      md_seq_num : N;
      session_trading_day : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (session_trading_day record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (md_seq_num record) ++
      encode_uint_le 2 (session_trading_day record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (md_seq_num_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (session_trading_day_value, bytes) =>
              Some ({| md_seq_num := md_seq_num_value; session_trading_day := session_trading_day_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 10.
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

  End StartOfDayMessage.

  Module EndOfDayMessage.

    (** EndOfDayMessage *)
    Record t := {
      md_seq_num : N;
      session_trading_day : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (session_trading_day record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (md_seq_num record) ++
      encode_uint_le 2 (session_trading_day record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (md_seq_num_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (session_trading_day_value, bytes) =>
              Some ({| md_seq_num := md_seq_num_value; session_trading_day := session_trading_day_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 10.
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

  End EndOfDayMessage.

  Module HealthStatusMessage.

    (** HealthStatusMessage *)
    Record t := {
      md_seq_num : N;
      event_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (event_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (md_seq_num record) ++
      encode_uint_le 8 (event_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (md_seq_num_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (event_time_value, bytes) =>
              Some ({| md_seq_num := md_seq_num_value; event_time := event_time_value |}, bytes)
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

  End HealthStatusMessage.

  Module TechnicalNotificationMessage.

    (** TechnicalNotificationMessage *)
    Record t := {
      md_seq_num_optional : N;
      technical_notification_type : N;
      rebroadcast_indicator : N;
      retransmission_start_time : N;
      retransmission_end_time : N;
      symbol_index_optional : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_seq_num_optional record < 256 ^ N.of_nat 8)%N /\
      (technical_notification_type record < 256 ^ N.of_nat 1)%N /\
      (rebroadcast_indicator record < 256 ^ N.of_nat 1)%N /\
      (retransmission_start_time record < 256 ^ N.of_nat 8)%N /\
      (retransmission_end_time record < 256 ^ N.of_nat 8)%N /\
      (symbol_index_optional record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (md_seq_num_optional record) ++
      encode_uint 1 (technical_notification_type record) ++
      encode_uint 1 (rebroadcast_indicator record) ++
      encode_uint_le 8 (retransmission_start_time record) ++
      encode_uint_le 8 (retransmission_end_time record) ++
      encode_uint_le 4 (symbol_index_optional record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (md_seq_num_optional_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (technical_notification_type_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (rebroadcast_indicator_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (retransmission_start_time_value, bytes) =>
                      match decode_uint_le 8 bytes with
                      | None => None
                      | Some (retransmission_end_time_value, bytes) =>
                          match decode_uint_le 4 bytes with
                          | None => None
                          | Some (symbol_index_optional_value, bytes) =>
                              Some ({| md_seq_num_optional := md_seq_num_optional_value; technical_notification_type := technical_notification_type_value; rebroadcast_indicator := rebroadcast_indicator_value; retransmission_start_time := retransmission_start_time_value; retransmission_end_time := retransmission_end_time_value; symbol_index_optional := symbol_index_optional_value |}, bytes)
                          end
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 30.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 bound_5]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End TechnicalNotificationMessage.

  Module GroupSizeEncoding.

    (** groupSizeEncoding *)
    Record t := {
      block_length_uint_8 : N;
      num_in_group : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (block_length_uint_8 record < 256 ^ N.of_nat 1)%N /\
      (num_in_group record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (block_length_uint_8 record) ++
      encode_uint 1 (num_in_group record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (block_length_uint_8_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (num_in_group_value, bytes) =>
              Some ({| block_length_uint_8 := block_length_uint_8_value; num_in_group := num_in_group_value |}, bytes)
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

  End GroupSizeEncoding.

  Module RealTimeIndexMessage.

    (** RealTimeIndexMessage *)
    Record t := {
      md_seq_num : N;
      rebroadcast_indicator : N;
      emm : N;
      event_time : N;
      symbol_index : N;
      index_level : N;
      pctg_of_capitalization : N;
      prct_varfrom_prev_close : N;
      num_traded_instruments : N;
      index_level_type : N;
      index_price_code : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (rebroadcast_indicator record < 256 ^ N.of_nat 1)%N /\
      (emm record < 256 ^ N.of_nat 1)%N /\
      (event_time record < 256 ^ N.of_nat 8)%N /\
      (symbol_index record < 256 ^ N.of_nat 4)%N /\
      (index_level record < 256 ^ N.of_nat 8)%N /\
      (pctg_of_capitalization record < 256 ^ N.of_nat 8)%N /\
      (prct_varfrom_prev_close record < 256 ^ N.of_nat 8)%N /\
      (num_traded_instruments record < 256 ^ N.of_nat 2)%N /\
      (index_level_type record < 256 ^ N.of_nat 1)%N /\
      (index_price_code record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (md_seq_num record) ++
      encode_uint 1 (rebroadcast_indicator record) ++
      encode_uint 1 (emm record) ++
      encode_uint_le 8 (event_time record) ++
      encode_uint_le 4 (symbol_index record) ++
      encode_uint_le 8 (index_level record) ++
      encode_uint_le 8 (pctg_of_capitalization record) ++
      encode_uint_le 8 (prct_varfrom_prev_close record) ++
      encode_uint_le 2 (num_traded_instruments record) ++
      encode_uint 1 (index_level_type record) ++
      encode_uint 1 (index_price_code record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (md_seq_num_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (rebroadcast_indicator_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (emm_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (event_time_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (symbol_index_value, bytes) =>
                          match decode_uint_le 8 bytes with
                          | None => None
                          | Some (index_level_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (pctg_of_capitalization_value, bytes) =>
                                  match decode_uint_le 8 bytes with
                                  | None => None
                                  | Some (prct_varfrom_prev_close_value, bytes) =>
                                      match decode_uint_le 2 bytes with
                                      | None => None
                                      | Some (num_traded_instruments_value, bytes) =>
                                          match decode_uint 1 bytes with
                                          | None => None
                                          | Some (index_level_type_value, bytes) =>
                                              match decode_uint 1 bytes with
                                              | None => None
                                              | Some (index_price_code_value, bytes) =>
                                                  Some ({| md_seq_num := md_seq_num_value; rebroadcast_indicator := rebroadcast_indicator_value; emm := emm_value; event_time := event_time_value; symbol_index := symbol_index_value; index_level := index_level_value; pctg_of_capitalization := pctg_of_capitalization_value; prct_varfrom_prev_close := prct_varfrom_prev_close_value; num_traded_instruments := num_traded_instruments_value; index_level_type := index_level_type_value; index_price_code := index_price_code_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 50.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 bound_10]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      rewrite decode_encode_uint_le by exact bound_5.
      rewrite decode_encode_uint_le by exact bound_6.
      rewrite decode_encode_uint_le by exact bound_7.
      rewrite decode_encode_uint_le by exact bound_8.
      rewrite decode_encode_uint by exact bound_9.
      rewrite decode_encode_uint by exact bound_10.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End RealTimeIndexMessage.

  Module IndexSummaryMessage.

    (** IndexSummaryMessage *)
    Record t := {
      md_seq_num : N;
      rebroadcast_indicator : N;
      emm : N;
      event_time : N;
      symbol_index : N;
      opening_level : N;
      opening_time : N;
      confirmed_reference_level : N;
      confirmed_reference_time : N;
      closing_reference_level : N;
      closing_reference_time : N;
      prct_varfrom_prev_close : N;
      high_level : N;
      high_time : N;
      low_level : N;
      low_time : N;
      liquidation_level : N;
      liquidation_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (rebroadcast_indicator record < 256 ^ N.of_nat 1)%N /\
      (emm record < 256 ^ N.of_nat 1)%N /\
      (event_time record < 256 ^ N.of_nat 8)%N /\
      (symbol_index record < 256 ^ N.of_nat 4)%N /\
      (opening_level record < 256 ^ N.of_nat 8)%N /\
      (opening_time record < 256 ^ N.of_nat 8)%N /\
      (confirmed_reference_level record < 256 ^ N.of_nat 8)%N /\
      (confirmed_reference_time record < 256 ^ N.of_nat 8)%N /\
      (closing_reference_level record < 256 ^ N.of_nat 8)%N /\
      (closing_reference_time record < 256 ^ N.of_nat 8)%N /\
      (prct_varfrom_prev_close record < 256 ^ N.of_nat 8)%N /\
      (high_level record < 256 ^ N.of_nat 8)%N /\
      (high_time record < 256 ^ N.of_nat 8)%N /\
      (low_level record < 256 ^ N.of_nat 8)%N /\
      (low_time record < 256 ^ N.of_nat 8)%N /\
      (liquidation_level record < 256 ^ N.of_nat 8)%N /\
      (liquidation_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (md_seq_num record) ++
      encode_uint 1 (rebroadcast_indicator record) ++
      encode_uint 1 (emm record) ++
      encode_uint_le 8 (event_time record) ++
      encode_uint_le 4 (symbol_index record) ++
      encode_uint_le 8 (opening_level record) ++
      encode_uint_le 8 (opening_time record) ++
      encode_uint_le 8 (confirmed_reference_level record) ++
      encode_uint_le 8 (confirmed_reference_time record) ++
      encode_uint_le 8 (closing_reference_level record) ++
      encode_uint_le 8 (closing_reference_time record) ++
      encode_uint_le 8 (prct_varfrom_prev_close record) ++
      encode_uint_le 8 (high_level record) ++
      encode_uint_le 8 (high_time record) ++
      encode_uint_le 8 (low_level record) ++
      encode_uint_le 8 (low_time record) ++
      encode_uint_le 8 (liquidation_level record) ++
      encode_uint_le 8 (liquidation_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (md_seq_num_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (rebroadcast_indicator_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (emm_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (event_time_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (symbol_index_value, bytes) =>
                          match decode_uint_le 8 bytes with
                          | None => None
                          | Some (opening_level_value, bytes) =>
                              match decode_uint_le 8 bytes with
                              | None => None
                              | Some (opening_time_value, bytes) =>
                                  match decode_uint_le 8 bytes with
                                  | None => None
                                  | Some (confirmed_reference_level_value, bytes) =>
                                      match decode_uint_le 8 bytes with
                                      | None => None
                                      | Some (confirmed_reference_time_value, bytes) =>
                                          match decode_uint_le 8 bytes with
                                          | None => None
                                          | Some (closing_reference_level_value, bytes) =>
                                              match decode_uint_le 8 bytes with
                                              | None => None
                                              | Some (closing_reference_time_value, bytes) =>
                                                  match decode_uint_le 8 bytes with
                                                  | None => None
                                                  | Some (prct_varfrom_prev_close_value, bytes) =>
                                                      match decode_uint_le 8 bytes with
                                                      | None => None
                                                      | Some (high_level_value, bytes) =>
                                                          match decode_uint_le 8 bytes with
                                                          | None => None
                                                          | Some (high_time_value, bytes) =>
                                                              match decode_uint_le 8 bytes with
                                                              | None => None
                                                              | Some (low_level_value, bytes) =>
                                                                  match decode_uint_le 8 bytes with
                                                                  | None => None
                                                                  | Some (low_time_value, bytes) =>
                                                                      match decode_uint_le 8 bytes with
                                                                      | None => None
                                                                      | Some (liquidation_level_value, bytes) =>
                                                                          match decode_uint_le 8 bytes with
                                                                          | None => None
                                                                          | Some (liquidation_time_value, bytes) =>
                                                                              Some ({| md_seq_num := md_seq_num_value; rebroadcast_indicator := rebroadcast_indicator_value; emm := emm_value; event_time := event_time_value; symbol_index := symbol_index_value; opening_level := opening_level_value; opening_time := opening_time_value; confirmed_reference_level := confirmed_reference_level_value; confirmed_reference_time := confirmed_reference_time_value; closing_reference_level := closing_reference_level_value; closing_reference_time := closing_reference_time_value; prct_varfrom_prev_close := prct_varfrom_prev_close_value; high_level := high_level_value; high_time := high_time_value; low_level := low_level_value; low_time := low_time_value; liquidation_level := liquidation_level_value; liquidation_time := liquidation_time_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 126.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 bound_17]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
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
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End IndexSummaryMessage.

  Module StartOfSnapshotMessage.

    (** StartOfSnapshotMessage *)
    Record t := {
      last_md_seq_num : N;
      snapshot_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (last_md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (snapshot_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (last_md_seq_num record) ++
      encode_uint_le 8 (snapshot_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (last_md_seq_num_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (snapshot_time_value, bytes) =>
              Some ({| last_md_seq_num := last_md_seq_num_value; snapshot_time := snapshot_time_value |}, bytes)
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

  End StartOfSnapshotMessage.

  Module EndOfSnapshotMessage.

    (** EndOfSnapshotMessage *)
    Record t := {
      last_md_seq_num : N;
      snapshot_time : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (last_md_seq_num record < 256 ^ N.of_nat 8)%N /\
      (snapshot_time record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (last_md_seq_num record) ++
      encode_uint_le 8 (snapshot_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (last_md_seq_num_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (snapshot_time_value, bytes) =>
              Some ({| last_md_seq_num := last_md_seq_num_value; snapshot_time := snapshot_time_value |}, bytes)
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

  End EndOfSnapshotMessage.

  Module ChannelsConfigurationMessage.

    (** ChannelsConfigurationMessage *)
    Record t := {
      message_name : list byte;
      session_trading_day : N;
      kafka_topic_name : list byte;
      kafka_topic_content_label : list byte;
      data_set_family : list byte;
      environment : N;
      partition_number : N;
      optiq_segment_optional : N;
      subsegment : N;
      channel_type : N;
      emitter_type : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (message_name record) = 255 /\
      (session_trading_day record < 256 ^ N.of_nat 2)%N /\
      Datatypes.length (kafka_topic_name record) = 20 /\
      Datatypes.length (kafka_topic_content_label record) = 255 /\
      Datatypes.length (data_set_family record) = 255 /\
      (environment record < 256 ^ N.of_nat 1)%N /\
      (partition_number record < 256 ^ N.of_nat 1)%N /\
      (optiq_segment_optional record < 256 ^ N.of_nat 1)%N /\
      (subsegment record < 256 ^ N.of_nat 1)%N /\
      (channel_type record < 256 ^ N.of_nat 1)%N /\
      (emitter_type record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 255 (message_name record) ++
      encode_uint_le 2 (session_trading_day record) ++
      encode_bytes 20 (kafka_topic_name record) ++
      encode_bytes 255 (kafka_topic_content_label record) ++
      encode_bytes 255 (data_set_family record) ++
      encode_uint 1 (environment record) ++
      encode_uint 1 (partition_number record) ++
      encode_uint 1 (optiq_segment_optional record) ++
      encode_uint 1 (subsegment record) ++
      encode_uint 1 (channel_type record) ++
      encode_uint 1 (emitter_type record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 255 bytes with
      | None => None
      | Some (message_name_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (session_trading_day_value, bytes) =>
              match decode_bytes 20 bytes with
              | None => None
              | Some (kafka_topic_name_value, bytes) =>
                  match decode_bytes 255 bytes with
                  | None => None
                  | Some (kafka_topic_content_label_value, bytes) =>
                      match decode_bytes 255 bytes with
                      | None => None
                      | Some (data_set_family_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (environment_value, bytes) =>
                              match decode_uint 1 bytes with
                              | None => None
                              | Some (partition_number_value, bytes) =>
                                  match decode_uint 1 bytes with
                                  | None => None
                                  | Some (optiq_segment_optional_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (subsegment_value, bytes) =>
                                          match decode_uint 1 bytes with
                                          | None => None
                                          | Some (channel_type_value, bytes) =>
                                              match decode_uint 1 bytes with
                                              | None => None
                                              | Some (emitter_type_value, bytes) =>
                                                  Some ({| message_name := message_name_value; session_trading_day := session_trading_day_value; kafka_topic_name := kafka_topic_name_value; kafka_topic_content_label := kafka_topic_content_label_value; data_set_family := data_set_family_value; environment := environment_value; partition_number := partition_number_value; optiq_segment_optional := optiq_segment_optional_value; subsegment := subsegment_value; channel_type := channel_type_value; emitter_type := emitter_type_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 793.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 bound_10]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite decode_encode_uint by exact bound_6.
      rewrite decode_encode_uint by exact bound_7.
      rewrite decode_encode_uint by exact bound_8.
      rewrite decode_encode_uint by exact bound_9.
      rewrite decode_encode_uint by exact bound_10.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End ChannelsConfigurationMessage.

End EuronextOptiqStreamProV667.
