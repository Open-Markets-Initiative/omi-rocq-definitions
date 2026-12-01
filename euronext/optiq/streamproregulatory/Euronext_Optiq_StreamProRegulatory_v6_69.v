From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Euronext Stream Pro Regulatory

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

    License: MIT No Attribution
  *)

Module EuronextOptiqStreamProRegulatoryV669.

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

  Module Rts1PreTradeTransparencyMessage.

    (** RTS1PreTradeTransparencyMessage *)
    Record t := {
      update_date_and_time : list byte;
      instrument_identification_code : list byte;
      side : list byte;
      market_maker : list byte;
      price : list byte;
      price_currency : list byte;
      price_notation : list byte;
      quantity : list byte;
      quantity_currency : list byte;
      aggregated_number_of_orders_and_quotes : list byte;
      venue : list byte;
      trading_system_type : list byte;
      trading_phase : list byte;
      publication_date_and_time : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (update_date_and_time record) = 28 /\
      Datatypes.length (instrument_identification_code record) = 12 /\
      Datatypes.length (side record) = 4 /\
      Datatypes.length (market_maker record) = 20 /\
      Datatypes.length (price record) = 20 /\
      Datatypes.length (price_currency record) = 3 /\
      Datatypes.length (price_notation record) = 4 /\
      Datatypes.length (quantity record) = 20 /\
      Datatypes.length (quantity_currency record) = 3 /\
      Datatypes.length (aggregated_number_of_orders_and_quotes record) = 18 /\
      Datatypes.length (venue record) = 4 /\
      Datatypes.length (trading_system_type record) = 4 /\
      Datatypes.length (trading_phase record) = 4 /\
      Datatypes.length (publication_date_and_time record) = 28.

    Definition encode (record : t) : list byte :=
      encode_bytes 28 (update_date_and_time record) ++
      encode_bytes 12 (instrument_identification_code record) ++
      encode_bytes 4 (side record) ++
      encode_bytes 20 (market_maker record) ++
      encode_bytes 20 (price record) ++
      encode_bytes 3 (price_currency record) ++
      encode_bytes 4 (price_notation record) ++
      encode_bytes 20 (quantity record) ++
      encode_bytes 3 (quantity_currency record) ++
      encode_bytes 18 (aggregated_number_of_orders_and_quotes record) ++
      encode_bytes 4 (venue record) ++
      encode_bytes 4 (trading_system_type record) ++
      encode_bytes 4 (trading_phase record) ++
      encode_bytes 28 (publication_date_and_time record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 28 bytes with
      | None => None
      | Some (update_date_and_time_value, bytes) =>
          match decode_bytes 12 bytes with
          | None => None
          | Some (instrument_identification_code_value, bytes) =>
              match decode_bytes 4 bytes with
              | None => None
              | Some (side_value, bytes) =>
                  match decode_bytes 20 bytes with
                  | None => None
                  | Some (market_maker_value, bytes) =>
                      match decode_bytes 20 bytes with
                      | None => None
                      | Some (price_value, bytes) =>
                          match decode_bytes 3 bytes with
                          | None => None
                          | Some (price_currency_value, bytes) =>
                              match decode_bytes 4 bytes with
                              | None => None
                              | Some (price_notation_value, bytes) =>
                                  match decode_bytes 20 bytes with
                                  | None => None
                                  | Some (quantity_value, bytes) =>
                                      match decode_bytes 3 bytes with
                                      | None => None
                                      | Some (quantity_currency_value, bytes) =>
                                          match decode_bytes 18 bytes with
                                          | None => None
                                          | Some (aggregated_number_of_orders_and_quotes_value, bytes) =>
                                              match decode_bytes 4 bytes with
                                              | None => None
                                              | Some (venue_value, bytes) =>
                                                  match decode_bytes 4 bytes with
                                                  | None => None
                                                  | Some (trading_system_type_value, bytes) =>
                                                      match decode_bytes 4 bytes with
                                                      | None => None
                                                      | Some (trading_phase_value, bytes) =>
                                                          match decode_bytes 28 bytes with
                                                          | None => None
                                                          | Some (publication_date_and_time_value, bytes) =>
                                                              Some ({| update_date_and_time := update_date_and_time_value; instrument_identification_code := instrument_identification_code_value; side := side_value; market_maker := market_maker_value; price := price_value; price_currency := price_currency_value; price_notation := price_notation_value; quantity := quantity_value; quantity_currency := quantity_currency_value; aggregated_number_of_orders_and_quotes := aggregated_number_of_orders_and_quotes_value; venue := venue_value; trading_system_type := trading_system_type_value; trading_phase := trading_phase_value; publication_date_and_time := publication_date_and_time_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 172.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 bound_13]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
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

  End Rts1PreTradeTransparencyMessage.

  Module Rts1PostTradeTransparencyMessage.

    (** RTS1PostTradeTransparencyMessage *)
    Record t := {
      trading_date_and_time : list byte;
      instrument_identification_code : list byte;
      price : list byte;
      missing_price : list byte;
      price_currency : list byte;
      price_notation : list byte;
      quantity : list byte;
      venue_of_execution : list byte;
      third_country_trading_venue_execution : list byte;
      trading_system_type : list byte;
      publication_date_and_time : list byte;
      venue_of_publication : list byte;
      transaction_identification_code : list byte;
      flags : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (trading_date_and_time record) = 28 /\
      Datatypes.length (instrument_identification_code record) = 12 /\
      Datatypes.length (price record) = 20 /\
      Datatypes.length (missing_price record) = 4 /\
      Datatypes.length (price_currency record) = 3 /\
      Datatypes.length (price_notation record) = 4 /\
      Datatypes.length (quantity record) = 20 /\
      Datatypes.length (venue_of_execution record) = 4 /\
      Datatypes.length (third_country_trading_venue_execution record) = 4 /\
      Datatypes.length (trading_system_type record) = 4 /\
      Datatypes.length (publication_date_and_time record) = 28 /\
      Datatypes.length (venue_of_publication record) = 4 /\
      Datatypes.length (transaction_identification_code record) = 52 /\
      Datatypes.length (flags record) = 100.

    Definition encode (record : t) : list byte :=
      encode_bytes 28 (trading_date_and_time record) ++
      encode_bytes 12 (instrument_identification_code record) ++
      encode_bytes 20 (price record) ++
      encode_bytes 4 (missing_price record) ++
      encode_bytes 3 (price_currency record) ++
      encode_bytes 4 (price_notation record) ++
      encode_bytes 20 (quantity record) ++
      encode_bytes 4 (venue_of_execution record) ++
      encode_bytes 4 (third_country_trading_venue_execution record) ++
      encode_bytes 4 (trading_system_type record) ++
      encode_bytes 28 (publication_date_and_time record) ++
      encode_bytes 4 (venue_of_publication record) ++
      encode_bytes 52 (transaction_identification_code record) ++
      encode_bytes 100 (flags record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 28 bytes with
      | None => None
      | Some (trading_date_and_time_value, bytes) =>
          match decode_bytes 12 bytes with
          | None => None
          | Some (instrument_identification_code_value, bytes) =>
              match decode_bytes 20 bytes with
              | None => None
              | Some (price_value, bytes) =>
                  match decode_bytes 4 bytes with
                  | None => None
                  | Some (missing_price_value, bytes) =>
                      match decode_bytes 3 bytes with
                      | None => None
                      | Some (price_currency_value, bytes) =>
                          match decode_bytes 4 bytes with
                          | None => None
                          | Some (price_notation_value, bytes) =>
                              match decode_bytes 20 bytes with
                              | None => None
                              | Some (quantity_value, bytes) =>
                                  match decode_bytes 4 bytes with
                                  | None => None
                                  | Some (venue_of_execution_value, bytes) =>
                                      match decode_bytes 4 bytes with
                                      | None => None
                                      | Some (third_country_trading_venue_execution_value, bytes) =>
                                          match decode_bytes 4 bytes with
                                          | None => None
                                          | Some (trading_system_type_value, bytes) =>
                                              match decode_bytes 28 bytes with
                                              | None => None
                                              | Some (publication_date_and_time_value, bytes) =>
                                                  match decode_bytes 4 bytes with
                                                  | None => None
                                                  | Some (venue_of_publication_value, bytes) =>
                                                      match decode_bytes 52 bytes with
                                                      | None => None
                                                      | Some (transaction_identification_code_value, bytes) =>
                                                          match decode_bytes 100 bytes with
                                                          | None => None
                                                          | Some (flags_value, bytes) =>
                                                              Some ({| trading_date_and_time := trading_date_and_time_value; instrument_identification_code := instrument_identification_code_value; price := price_value; missing_price := missing_price_value; price_currency := price_currency_value; price_notation := price_notation_value; quantity := quantity_value; venue_of_execution := venue_of_execution_value; third_country_trading_venue_execution := third_country_trading_venue_execution_value; trading_system_type := trading_system_type_value; publication_date_and_time := publication_date_and_time_value; venue_of_publication := venue_of_publication_value; transaction_identification_code := transaction_identification_code_value; flags := flags_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 287.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 bound_13]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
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

  End Rts1PostTradeTransparencyMessage.

  Module Rts2PostTradeTransparencyMessage.

    (** RTS2PostTradeTransparencyMessage *)
    Record t := {
      trading_date_and_time : list byte;
      instrument_identification_code : list byte;
      price : list byte;
      missing_price : list byte;
      price_currency : list byte;
      price_notation : list byte;
      quantity : list byte;
      quantity_in_measurement_unit : list byte;
      notation_of_the_quantity_in_measurement_unit : list byte;
      notional_amount : list byte;
      notional_currency : list byte;
      venue_of_execution : list byte;
      third_country_trading_venue_execution : list byte;
      publication_date_and_time : list byte;
      venue_of_publication : list byte;
      transaction_identification_code : list byte;
      transaction_to_be_cleared : list byte;
      flags : list byte;
      trading_system : list byte;
      number_of_transactions : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (trading_date_and_time record) = 28 /\
      Datatypes.length (instrument_identification_code record) = 12 /\
      Datatypes.length (price record) = 20 /\
      Datatypes.length (missing_price record) = 4 /\
      Datatypes.length (price_currency record) = 3 /\
      Datatypes.length (price_notation record) = 4 /\
      Datatypes.length (quantity record) = 20 /\
      Datatypes.length (quantity_in_measurement_unit record) = 20 /\
      Datatypes.length (notation_of_the_quantity_in_measurement_unit record) = 4 /\
      Datatypes.length (notional_amount record) = 20 /\
      Datatypes.length (notional_currency record) = 3 /\
      Datatypes.length (venue_of_execution record) = 4 /\
      Datatypes.length (third_country_trading_venue_execution record) = 4 /\
      Datatypes.length (publication_date_and_time record) = 28 /\
      Datatypes.length (venue_of_publication record) = 4 /\
      Datatypes.length (transaction_identification_code record) = 52 /\
      Datatypes.length (transaction_to_be_cleared record) = 5 /\
      Datatypes.length (flags record) = 100 /\
      Datatypes.length (trading_system record) = 4 /\
      Datatypes.length (number_of_transactions record) = 20.

    Definition encode (record : t) : list byte :=
      encode_bytes 28 (trading_date_and_time record) ++
      encode_bytes 12 (instrument_identification_code record) ++
      encode_bytes 20 (price record) ++
      encode_bytes 4 (missing_price record) ++
      encode_bytes 3 (price_currency record) ++
      encode_bytes 4 (price_notation record) ++
      encode_bytes 20 (quantity record) ++
      encode_bytes 20 (quantity_in_measurement_unit record) ++
      encode_bytes 4 (notation_of_the_quantity_in_measurement_unit record) ++
      encode_bytes 20 (notional_amount record) ++
      encode_bytes 3 (notional_currency record) ++
      encode_bytes 4 (venue_of_execution record) ++
      encode_bytes 4 (third_country_trading_venue_execution record) ++
      encode_bytes 28 (publication_date_and_time record) ++
      encode_bytes 4 (venue_of_publication record) ++
      encode_bytes 52 (transaction_identification_code record) ++
      encode_bytes 5 (transaction_to_be_cleared record) ++
      encode_bytes 100 (flags record) ++
      encode_bytes 4 (trading_system record) ++
      encode_bytes 20 (number_of_transactions record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 28 bytes with
      | None => None
      | Some (trading_date_and_time_value, bytes) =>
          match decode_bytes 12 bytes with
          | None => None
          | Some (instrument_identification_code_value, bytes) =>
              match decode_bytes 20 bytes with
              | None => None
              | Some (price_value, bytes) =>
                  match decode_bytes 4 bytes with
                  | None => None
                  | Some (missing_price_value, bytes) =>
                      match decode_bytes 3 bytes with
                      | None => None
                      | Some (price_currency_value, bytes) =>
                          match decode_bytes 4 bytes with
                          | None => None
                          | Some (price_notation_value, bytes) =>
                              match decode_bytes 20 bytes with
                              | None => None
                              | Some (quantity_value, bytes) =>
                                  match decode_bytes 20 bytes with
                                  | None => None
                                  | Some (quantity_in_measurement_unit_value, bytes) =>
                                      match decode_bytes 4 bytes with
                                      | None => None
                                      | Some (notation_of_the_quantity_in_measurement_unit_value, bytes) =>
                                          match decode_bytes 20 bytes with
                                          | None => None
                                          | Some (notional_amount_value, bytes) =>
                                              match decode_bytes 3 bytes with
                                              | None => None
                                              | Some (notional_currency_value, bytes) =>
                                                  match decode_bytes 4 bytes with
                                                  | None => None
                                                  | Some (venue_of_execution_value, bytes) =>
                                                      match decode_bytes 4 bytes with
                                                      | None => None
                                                      | Some (third_country_trading_venue_execution_value, bytes) =>
                                                          match decode_bytes 28 bytes with
                                                          | None => None
                                                          | Some (publication_date_and_time_value, bytes) =>
                                                              match decode_bytes 4 bytes with
                                                              | None => None
                                                              | Some (venue_of_publication_value, bytes) =>
                                                                  match decode_bytes 52 bytes with
                                                                  | None => None
                                                                  | Some (transaction_identification_code_value, bytes) =>
                                                                      match decode_bytes 5 bytes with
                                                                      | None => None
                                                                      | Some (transaction_to_be_cleared_value, bytes) =>
                                                                          match decode_bytes 100 bytes with
                                                                          | None => None
                                                                          | Some (flags_value, bytes) =>
                                                                              match decode_bytes 4 bytes with
                                                                              | None => None
                                                                              | Some (trading_system_value, bytes) =>
                                                                                  match decode_bytes 20 bytes with
                                                                                  | None => None
                                                                                  | Some (number_of_transactions_value, bytes) =>
                                                                                      Some ({| trading_date_and_time := trading_date_and_time_value; instrument_identification_code := instrument_identification_code_value; price := price_value; missing_price := missing_price_value; price_currency := price_currency_value; price_notation := price_notation_value; quantity := quantity_value; quantity_in_measurement_unit := quantity_in_measurement_unit_value; notation_of_the_quantity_in_measurement_unit := notation_of_the_quantity_in_measurement_unit_value; notional_amount := notional_amount_value; notional_currency := notional_currency_value; venue_of_execution := venue_of_execution_value; third_country_trading_venue_execution := third_country_trading_venue_execution_value; publication_date_and_time := publication_date_and_time_value; venue_of_publication := venue_of_publication_value; transaction_identification_code := transaction_identification_code_value; transaction_to_be_cleared := transaction_to_be_cleared_value; flags := flags_value; trading_system := trading_system_value; number_of_transactions := number_of_transactions_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 359.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 [bound_17 [bound_18 bound_19]]]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_bytes by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_bytes by exact bound_4.
      rewrite decode_encode_bytes by exact bound_5.
      rewrite decode_encode_bytes by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_bytes by exact bound_8.
      rewrite decode_encode_bytes by exact bound_9.
      rewrite decode_encode_bytes by exact bound_10.
      rewrite decode_encode_bytes by exact bound_11.
      rewrite decode_encode_bytes by exact bound_12.
      rewrite decode_encode_bytes by exact bound_13.
      rewrite decode_encode_bytes by exact bound_14.
      rewrite decode_encode_bytes by exact bound_15.
      rewrite decode_encode_bytes by exact bound_16.
      rewrite decode_encode_bytes by exact bound_17.
      rewrite decode_encode_bytes by exact bound_18.
      rewrite decode_encode_bytes by exact bound_19.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End Rts2PostTradeTransparencyMessage.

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
      optiq_segment : N;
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
      (optiq_segment record < 256 ^ N.of_nat 1)%N /\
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
      encode_uint 1 (optiq_segment record) ++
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
                                  | Some (optiq_segment_value, bytes) =>
                                      match decode_uint 1 bytes with
                                      | None => None
                                      | Some (subsegment_value, bytes) =>
                                          match decode_uint 1 bytes with
                                          | None => None
                                          | Some (channel_type_value, bytes) =>
                                              match decode_uint 1 bytes with
                                              | None => None
                                              | Some (emitter_type_value, bytes) =>
                                                  Some ({| message_name := message_name_value; session_trading_day := session_trading_day_value; kafka_topic_name := kafka_topic_name_value; kafka_topic_content_label := kafka_topic_content_label_value; data_set_family := data_set_family_value; environment := environment_value; partition_number := partition_number_value; optiq_segment := optiq_segment_value; subsegment := subsegment_value; channel_type := channel_type_value; emitter_type := emitter_type_value |}, bytes)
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

End EuronextOptiqStreamProRegulatoryV669.
