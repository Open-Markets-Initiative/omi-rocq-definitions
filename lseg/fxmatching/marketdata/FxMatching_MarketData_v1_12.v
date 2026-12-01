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
      - a block whose stated length holds more than its fields
      - a run counted by a field

    License: MIT No Attribution
  *)

Module FxMatchingMarketDataV112.

  Module BinaryPacketHeader.

    (** Standard technical header included in all packets sent *)
    Record t := {
      msg_seq_num : N;
      sending_time : N;
      hdr_len : N;
      hdr_ver : N;
      packet_len : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (msg_seq_num record < 256 ^ N.of_nat 8)%N /\
      (sending_time record < 256 ^ N.of_nat 8)%N /\
      (hdr_len record < 256 ^ N.of_nat 1)%N /\
      (hdr_ver record < 256 ^ N.of_nat 1)%N /\
      (packet_len record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (msg_seq_num record) ++
      encode_uint_le 8 (sending_time record) ++
      encode_uint 1 (hdr_len record) ++
      encode_uint 1 (hdr_ver record) ++
      encode_uint_le 2 (packet_len record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (msg_seq_num_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (sending_time_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (hdr_len_value, bytes) =>
                  match decode_uint 1 bytes with
                  | None => None
                  | Some (hdr_ver_value, bytes) =>
                      match decode_uint_le 2 bytes with
                      | None => None
                      | Some (packet_len_value, bytes) =>
                          Some ({| msg_seq_num := msg_seq_num_value; sending_time := sending_time_value; hdr_len := hdr_len_value; hdr_ver := hdr_ver_value; packet_len := packet_len_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 20.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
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
      rewrite decode_encode_uint by exact bound_2.
      rewrite decode_encode_uint by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End BinaryPacketHeader.

  Module SbeHeader.

    (** Simple Binary Encoding Header *)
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

  Module GroupSize.

    (** Repeating group dimensions *)
    Record t := {
      block_length : N;
      num_in_group : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (block_length record < 256 ^ N.of_nat 2)%N /\
      (num_in_group record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (block_length record) ++
      encode_uint_le 2 (num_in_group record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (block_length_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (num_in_group_value, bytes) =>
              Some ({| block_length := block_length_value; num_in_group := num_in_group_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 4.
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

  End GroupSize.

  Module TradeDate.

    (** Trade *)
    Record t := {
      year : N;
      month : N;
      day : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (year record < 256 ^ N.of_nat 2)%N /\
      (month record < 256 ^ N.of_nat 1)%N /\
      (day record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (year record) ++
      encode_uint 1 (month record) ++
      encode_uint 1 (day record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (year_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (month_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (day_value, bytes) =>
                  Some ({| year := year_value; month := month_value; day := day_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 4.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End TradeDate.

  Module SettlDate.

    (** Instrument list and definition *)
    Record t := {
      year : N;
      month : N;
      day : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (year record < 256 ^ N.of_nat 2)%N /\
      (month record < 256 ^ N.of_nat 1)%N /\
      (day record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 2 (year record) ++
      encode_uint 1 (month record) ++
      encode_uint 1 (day record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 2 bytes with
      | None => None
      | Some (year_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (month_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (day_value, bytes) =>
                  Some ({| year := year_value; month := month_value; day := day_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 4.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_uint_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint_le by exact bound_0.
      rewrite decode_encode_uint by exact bound_1.
      rewrite decode_encode_uint by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SettlDate.

  Module SnapshotConflationInterval.

    (** Instrument list and definition *)
    Record t := {
      hour : N;
      minute : N;
      second : N;
      millisecond : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (hour record < 256 ^ N.of_nat 1)%N /\
      (minute record < 256 ^ N.of_nat 1)%N /\
      (second record < 256 ^ N.of_nat 1)%N /\
      (millisecond record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (hour record) ++
      encode_uint 1 (minute record) ++
      encode_uint 1 (second record) ++
      encode_uint_le 2 (millisecond record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (hour_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (minute_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (second_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (millisecond_value, bytes) =>
                      Some ({| hour := hour_value; minute := minute_value; second := second_value; millisecond := millisecond_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 5.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SnapshotConflationInterval.

  Module IncRefreshConflationInterval.

    (** Instrument list and definition *)
    Record t := {
      hour : N;
      minute : N;
      second : N;
      millisecond : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (hour record < 256 ^ N.of_nat 1)%N /\
      (minute record < 256 ^ N.of_nat 1)%N /\
      (second record < 256 ^ N.of_nat 1)%N /\
      (millisecond record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (hour record) ++
      encode_uint 1 (minute record) ++
      encode_uint 1 (second record) ++
      encode_uint_le 2 (millisecond record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (hour_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (minute_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (second_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (millisecond_value, bytes) =>
                      Some ({| hour := hour_value; minute := minute_value; second := second_value; millisecond := millisecond_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 5.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End IncRefreshConflationInterval.

  Module TradesFeedConflationInterval.

    (** Instrument list and definition *)
    Record t := {
      hour : N;
      minute : N;
      second : N;
      millisecond : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (hour record < 256 ^ N.of_nat 1)%N /\
      (minute record < 256 ^ N.of_nat 1)%N /\
      (second record < 256 ^ N.of_nat 1)%N /\
      (millisecond record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (hour record) ++
      encode_uint 1 (minute record) ++
      encode_uint 1 (second record) ++
      encode_uint_le 2 (millisecond record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (hour_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (minute_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (second_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (millisecond_value, bytes) =>
                      Some ({| hour := hour_value; minute := minute_value; second := second_value; millisecond := millisecond_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 5.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End TradesFeedConflationInterval.

  Module SecurityDefinitionConflationInterval.

    (** Instrument list and definition *)
    Record t := {
      hour : N;
      minute : N;
      second : N;
      millisecond : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (hour record < 256 ^ N.of_nat 1)%N /\
      (minute record < 256 ^ N.of_nat 1)%N /\
      (second record < 256 ^ N.of_nat 1)%N /\
      (millisecond record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (hour record) ++
      encode_uint 1 (minute record) ++
      encode_uint 1 (second record) ++
      encode_uint_le 2 (millisecond record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (hour_value, bytes) =>
          match decode_uint 1 bytes with
          | None => None
          | Some (minute_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (second_value, bytes) =>
                  match decode_uint_le 2 bytes with
                  | None => None
                  | Some (millisecond_value, bytes) =>
                      Some ({| hour := hour_value; minute := minute_value; second := second_value; millisecond := millisecond_value |}, bytes)
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 5.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_uint_le_length. reflexivity.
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
      rewrite decode_encode_uint_le by exact bound_3.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End SecurityDefinitionConflationInterval.

  Module SecurityDefinition.

    (** Instrument list and definition *)
    Record t := {
      security_update_action : list byte;
      last_update_time : N;
      symbol : list byte;
      security_id : N;
      security_id_source : N;
      security_type : N;
      settl_date : SettlDate.t;
      currency_1 : list byte;
      currency_2 : list byte;
      rate_precision : N;
      left_dps : N;
      right_dps : N;
      cls : N;
      book_depth_price_threshold : N;
      snapshot_conflation_interval : SnapshotConflationInterval.t;
      inc_refresh_conflation_interval : IncRefreshConflationInterval.t;
      trades_feed_conflation_interval : TradesFeedConflationInterval.t;
      security_definition_conflation_interval : SecurityDefinitionConflationInterval.t;
      depth_of_book : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (security_update_action record) = 1 /\
      (last_update_time record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (symbol record) = 16 /\
      (security_id record < 256 ^ N.of_nat 4)%N /\
      (security_id_source record < 256 ^ N.of_nat 1)%N /\
      (security_type record < 256 ^ N.of_nat 1)%N /\
      SettlDate.bounded (settl_date record) /\
      Datatypes.length (currency_1 record) = 3 /\
      Datatypes.length (currency_2 record) = 3 /\
      (rate_precision record < 256 ^ N.of_nat 1)%N /\
      (left_dps record < 256 ^ N.of_nat 1)%N /\
      (right_dps record < 256 ^ N.of_nat 1)%N /\
      (cls record < 256 ^ N.of_nat 1)%N /\
      (book_depth_price_threshold record < 256 ^ N.of_nat 8)%N /\
      SnapshotConflationInterval.bounded (snapshot_conflation_interval record) /\
      IncRefreshConflationInterval.bounded (inc_refresh_conflation_interval record) /\
      TradesFeedConflationInterval.bounded (trades_feed_conflation_interval record) /\
      SecurityDefinitionConflationInterval.bounded (security_definition_conflation_interval record) /\
      (depth_of_book record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (security_update_action record) ++
      encode_uint_le 8 (last_update_time record) ++
      encode_bytes 16 (symbol record) ++
      encode_uint_le 4 (security_id record) ++
      encode_uint 1 (security_id_source record) ++
      encode_uint 1 (security_type record) ++
      SettlDate.encode (settl_date record) ++
      encode_bytes 3 (currency_1 record) ++
      encode_bytes 3 (currency_2 record) ++
      encode_uint 1 (rate_precision record) ++
      encode_uint 1 (left_dps record) ++
      encode_uint 1 (right_dps record) ++
      encode_uint 1 (cls record) ++
      encode_uint_le 8 (book_depth_price_threshold record) ++
      SnapshotConflationInterval.encode (snapshot_conflation_interval record) ++
      IncRefreshConflationInterval.encode (inc_refresh_conflation_interval record) ++
      TradesFeedConflationInterval.encode (trades_feed_conflation_interval record) ++
      SecurityDefinitionConflationInterval.encode (security_definition_conflation_interval record) ++
      encode_uint 1 (depth_of_book record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (security_update_action_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (last_update_time_value, bytes) =>
              match decode_bytes 16 bytes with
              | None => None
              | Some (symbol_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (security_id_value, bytes) =>
                      match decode_uint 1 bytes with
                      | None => None
                      | Some (security_id_source_value, bytes) =>
                          match decode_uint 1 bytes with
                          | None => None
                          | Some (security_type_value, bytes) =>
                              match SettlDate.decode bytes with
                              | None => None
                              | Some (settl_date_value, bytes) =>
                                  match decode_bytes 3 bytes with
                                  | None => None
                                  | Some (currency_1_value, bytes) =>
                                      match decode_bytes 3 bytes with
                                      | None => None
                                      | Some (currency_2_value, bytes) =>
                                          match decode_uint 1 bytes with
                                          | None => None
                                          | Some (rate_precision_value, bytes) =>
                                              match decode_uint 1 bytes with
                                              | None => None
                                              | Some (left_dps_value, bytes) =>
                                                  match decode_uint 1 bytes with
                                                  | None => None
                                                  | Some (right_dps_value, bytes) =>
                                                      match decode_uint 1 bytes with
                                                      | None => None
                                                      | Some (cls_value, bytes) =>
                                                          match decode_uint_le 8 bytes with
                                                          | None => None
                                                          | Some (book_depth_price_threshold_value, bytes) =>
                                                              match SnapshotConflationInterval.decode bytes with
                                                              | None => None
                                                              | Some (snapshot_conflation_interval_value, bytes) =>
                                                                  match IncRefreshConflationInterval.decode bytes with
                                                                  | None => None
                                                                  | Some (inc_refresh_conflation_interval_value, bytes) =>
                                                                      match TradesFeedConflationInterval.decode bytes with
                                                                      | None => None
                                                                      | Some (trades_feed_conflation_interval_value, bytes) =>
                                                                          match SecurityDefinitionConflationInterval.decode bytes with
                                                                          | None => None
                                                                          | Some (security_definition_conflation_interval_value, bytes) =>
                                                                              match decode_uint 1 bytes with
                                                                              | None => None
                                                                              | Some (depth_of_book_value, bytes) =>
                                                                                  Some ({| security_update_action := security_update_action_value; last_update_time := last_update_time_value; symbol := symbol_value; security_id := security_id_value; security_id_source := security_id_source_value; security_type := security_type_value; settl_date := settl_date_value; currency_1 := currency_1_value; currency_2 := currency_2_value; rate_precision := rate_precision_value; left_dps := left_dps_value; right_dps := right_dps_value; cls := cls_value; book_depth_price_threshold := book_depth_price_threshold_value; snapshot_conflation_interval := snapshot_conflation_interval_value; inc_refresh_conflation_interval := inc_refresh_conflation_interval_value; trades_feed_conflation_interval := trades_feed_conflation_interval_value; security_definition_conflation_interval := security_definition_conflation_interval_value; depth_of_book := depth_of_book_value |}, bytes)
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

    Theorem encode_length : forall record, Datatypes.length (encode record) = 74.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_le_length, !encode_uint_length, !SettlDate.encode_length, !SnapshotConflationInterval.encode_length, !IncRefreshConflationInterval.encode_length, !TradesFeedConflationInterval.encode_length, !SecurityDefinitionConflationInterval.encode_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 [bound_4 [bound_5 [bound_6 [bound_7 [bound_8 [bound_9 [bound_10 [bound_11 [bound_12 [bound_13 [bound_14 [bound_15 [bound_16 [bound_17 bound_18]]]]]]]]]]]]]]]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint by exact bound_4.
      rewrite decode_encode_uint by exact bound_5.
      rewrite SettlDate.decode_encode by exact bound_6.
      rewrite decode_encode_bytes by exact bound_7.
      rewrite decode_encode_bytes by exact bound_8.
      rewrite decode_encode_uint by exact bound_9.
      rewrite decode_encode_uint by exact bound_10.
      rewrite decode_encode_uint by exact bound_11.
      rewrite decode_encode_uint by exact bound_12.
      rewrite decode_encode_uint_le by exact bound_13.
      rewrite SnapshotConflationInterval.decode_encode by exact bound_14.
      rewrite IncRefreshConflationInterval.decode_encode by exact bound_15.
      rewrite TradesFeedConflationInterval.decode_encode by exact bound_16.
      rewrite SecurityDefinitionConflationInterval.decode_encode by exact bound_17.
      rewrite decode_encode_uint by exact bound_18.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec) | apply SettlDate.eq_dec | apply SnapshotConflationInterval.eq_dec | apply IncRefreshConflationInterval.eq_dec | apply TradesFeedConflationInterval.eq_dec | apply SecurityDefinitionConflationInterval.eq_dec]. Defined.

  End SecurityDefinition.

End FxMatchingMarketDataV112.
