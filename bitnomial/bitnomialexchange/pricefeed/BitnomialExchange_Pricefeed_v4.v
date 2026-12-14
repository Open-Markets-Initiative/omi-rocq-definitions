From Stdlib Require Import List.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Strings.Byte.
From Omi Require Import Wire.

Import ListNotations.

(** * Bitnomial Pricefeed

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
      - the dispatch that chooses a message by its type
      - a run counted by a field

    License: MIT No Attribution
  *)

Module BitnomialExchangePricefeedV4.

  Module BtpHeader.

    (** Btp header, carried by every message: it describes how the body is encoded *)
    Record t := {
      protocol_id : list byte;
      version : N;
      sequence_id : N;
      body_encoding : list byte;
      body_length : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (protocol_id record) = 2 /\
      (version record < 256 ^ N.of_nat 2)%N /\
      (sequence_id record < 256 ^ N.of_nat 4)%N /\
      Datatypes.length (body_encoding record) = 2 /\
      (body_length record < 256 ^ N.of_nat 2)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 2 (protocol_id record) ++
      encode_uint_le 2 (version record) ++
      encode_uint_le 4 (sequence_id record) ++
      encode_bytes 2 (body_encoding record) ++
      encode_uint_le 2 (body_length record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 2 bytes with
      | None => None
      | Some (protocol_id_value, bytes) =>
          match decode_uint_le 2 bytes with
          | None => None
          | Some (version_value, bytes) =>
              match decode_uint_le 4 bytes with
              | None => None
              | Some (sequence_id_value, bytes) =>
                  match decode_bytes 2 bytes with
                  | None => None
                  | Some (body_encoding_value, bytes) =>
                      match decode_uint_le 2 bytes with
                      | None => None
                      | Some (body_length_value, bytes) =>
                          Some ({| protocol_id := protocol_id_value; version := version_value; sequence_id := sequence_id_value; body_encoding := body_encoding_value; body_length := body_length_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 12.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 [bound_2 [bound_3 bound_4]]]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      rewrite decode_encode_bytes by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End BtpHeader.

  Module ListProductsRequest.

    (** List Products request (BTP version 4 onward): asks for the products currently available for subscription, answered with one Product Listing per product and a Product Listing End *)
    Record t := {
      list_products_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (list_products_id record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (list_products_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (list_products_id_value, bytes) =>
          Some ({| list_products_id := list_products_id_value |}, bytes)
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

  End ListProductsRequest.

  Module ProductListing.

    (** Product Listing (BTP version 4 onward): one per available product in reply to a List Products request *)
    Record t := {
      list_products_id : N;
      product_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (list_products_id record < 256 ^ N.of_nat 8)%N /\
      (product_id record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (list_products_id record) ++
      encode_uint_le 8 (product_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (list_products_id_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (product_id_value, bytes) =>
              Some ({| list_products_id := list_products_id_value; product_id := product_id_value |}, bytes)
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

  End ProductListing.

  Module ProductListingEnd.

    (** Product Listing End (BTP version 4 onward): terminates the reply to a List Products request *)
    Record t := {
      list_products_id : N;
      product_count : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (list_products_id record < 256 ^ N.of_nat 8)%N /\
      (product_count record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (list_products_id record) ++
      encode_uint_le 4 (product_count record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (list_products_id_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (product_count_value, bytes) =>
              Some ({| list_products_id := list_products_id_value; product_count := product_count_value |}, bytes)
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 12.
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

  End ProductListingEnd.

  Module Trade.

    (** Trade. Customers are not expected to mutate the book upon a trade: each is accompanied by the level updates that do, and trade updates from a match event are sent before them *)
    Record t := {
      ack_id : N;
      product_id : N;
      taker_side : list byte;
      price : N;
      quantity : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (ack_id record < 256 ^ N.of_nat 8)%N /\
      (product_id record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (taker_side record) = 1 /\
      (price record < 256 ^ N.of_nat 8)%N /\
      (quantity record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (ack_id record) ++
      encode_uint_le 8 (product_id record) ++
      encode_bytes 1 (taker_side record) ++
      encode_uint_le 8 (price record) ++
      encode_uint_le 4 (quantity record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (ack_id_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (product_id_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (taker_side_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (price_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (quantity_value, bytes) =>
                          Some ({| ack_id := ack_id_value; product_id := product_id_value; taker_side := taker_side_value; price := price_value; quantity := quantity_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 29.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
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
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End Trade.

  Module Level.

    (** Level update: the current quantity at the respective price level, a cleared level a zero quantity *)
    Record t := {
      ack_id : N;
      product_id : N;
      side : list byte;
      price : N;
      quantity : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (ack_id record < 256 ^ N.of_nat 8)%N /\
      (product_id record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (side record) = 1 /\
      (price record < 256 ^ N.of_nat 8)%N /\
      (quantity record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (ack_id record) ++
      encode_uint_le 8 (product_id record) ++
      encode_bytes 1 (side record) ++
      encode_uint_le 8 (price record) ++
      encode_uint_le 4 (quantity record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (ack_id_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (product_id_value, bytes) =>
              match decode_bytes 1 bytes with
              | None => None
              | Some (side_value, bytes) =>
                  match decode_uint_le 8 bytes with
                  | None => None
                  | Some (price_value, bytes) =>
                      match decode_uint_le 4 bytes with
                      | None => None
                      | Some (quantity_value, bytes) =>
                          Some ({| ack_id := ack_id_value; product_id := product_id_value; side := side_value; price := price_value; quantity := quantity_value |}, bytes)
                      end
                  end
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 29.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length. reflexivity.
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
      rewrite decode_encode_bytes by exact bound_2.
      rewrite decode_encode_uint_le by exact bound_3.
      rewrite decode_encode_uint_le by exact bound_4.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End Level.

  Module BlockTrade.

    (** Block Trade: very similar to a Trade except that it does not have takerSide and does not interact with the book *)
    Record t := {
      ack_id : N;
      product_id : N;
      price : N;
      quantity : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (ack_id record < 256 ^ N.of_nat 8)%N /\
      (product_id record < 256 ^ N.of_nat 8)%N /\
      (price record < 256 ^ N.of_nat 8)%N /\
      (quantity record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (ack_id record) ++
      encode_uint_le 8 (product_id record) ++
      encode_uint_le 8 (price record) ++
      encode_uint_le 4 (quantity record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (ack_id_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (product_id_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (price_value, bytes) =>
                  match decode_uint_le 4 bytes with
                  | None => None
                  | Some (quantity_value, bytes) =>
                      Some ({| ack_id := ack_id_value; product_id := product_id_value; price := price_value; quantity := quantity_value |}, bytes)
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

  End BlockTrade.

  Module LoginRequest.

    (** Login request. The Bitnomial trading system requires a Connection to be provisioned in order to login; ConnectionIDs are provided as a hex-encoded byte string that must be converted into a single uint64, and AuthTokens as hex-encoded byte strings *)
    Record t := {
      connection_id : N;
      auth_token : list byte;
      heartbeat_interval : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (connection_id record < 256 ^ N.of_nat 8)%N /\
      Datatypes.length (auth_token record) = 32 /\
      (heartbeat_interval record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint_le 8 (connection_id record) ++
      encode_bytes 32 (auth_token record) ++
      encode_uint 1 (heartbeat_interval record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint_le 8 bytes with
      | None => None
      | Some (connection_id_value, bytes) =>
          match decode_bytes 32 bytes with
          | None => None
          | Some (auth_token_value, bytes) =>
              match decode_uint 1 bytes with
              | None => None
              | Some (heartbeat_interval_value, bytes) =>
                  Some ({| connection_id := connection_id_value; auth_token := auth_token_value; heartbeat_interval := heartbeat_interval_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 41.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_le_length, !encode_bytes_length, !encode_uint_length. reflexivity.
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
      rewrite decode_encode_uint by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End LoginRequest.

  Module LogoutRequest.

    (** Logout request *)
    Record t := {
      persist_orders : list byte;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (persist_orders record) = 1.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (persist_orders record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (persist_orders_value, bytes) =>
          Some ({| persist_orders := persist_orders_value |}, bytes)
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

  End LogoutRequest.

  Module LoginLogoutReject.

    (** Login/out reply: the login or logout is rejected *)
    Record t := {
      reject_reason : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (reject_reason record < 256 ^ N.of_nat 1)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (reject_reason record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (reject_reason_value, bytes) =>
          Some ({| reject_reason := reject_reason_value |}, bytes)
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 1.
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

  End LoginLogoutReject.

  Module MarketStateMessage.

    (** Market state update, sent over the order entry and pricefeed connections with the same structure. Only Close is useful when constructing the book: it destroys the book, where Open and Halt do not alter it *)
    Record t := {
      market_state : list byte;
      ack_id : N;
      product_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      Datatypes.length (market_state record) = 1 /\
      (ack_id record < 256 ^ N.of_nat 8)%N /\
      (product_id record < 256 ^ N.of_nat 8)%N.

    Definition encode (record : t) : list byte :=
      encode_bytes 1 (market_state record) ++
      encode_uint_le 8 (ack_id record) ++
      encode_uint_le 8 (product_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_bytes 1 bytes with
      | None => None
      | Some (market_state_value, bytes) =>
          match decode_uint_le 8 bytes with
          | None => None
          | Some (ack_id_value, bytes) =>
              match decode_uint_le 8 bytes with
              | None => None
              | Some (product_id_value, bytes) =>
                  Some ({| market_state := market_state_value; ack_id := ack_id_value; product_id := product_id_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 17.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_bytes_length, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_bytes by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec | apply (list_eq_dec Byte.byte_eq_dec)]. Defined.

  End MarketStateMessage.

  Module DisconnectMessage.

    (** Disconnect message: an order entry gateway or pricefeed may disconnect a connection at any time for the Disconnect Reasons *)
    Record t := {
      disconnect_reason : N;
      expected_sequence_id : N;
      actual_sequence_id : N;
    }.

    (** What its fields must hold for its bytes to read back as it *)
    Definition bounded (record : t) : Prop :=
      (disconnect_reason record < 256 ^ N.of_nat 1)%N /\
      (expected_sequence_id record < 256 ^ N.of_nat 4)%N /\
      (actual_sequence_id record < 256 ^ N.of_nat 4)%N.

    Definition encode (record : t) : list byte :=
      encode_uint 1 (disconnect_reason record) ++
      encode_uint_le 4 (expected_sequence_id record) ++
      encode_uint_le 4 (actual_sequence_id record).

    Definition decode (bytes : list byte) : option (t * list byte) :=
      match decode_uint 1 bytes with
      | None => None
      | Some (disconnect_reason_value, bytes) =>
          match decode_uint_le 4 bytes with
          | None => None
          | Some (expected_sequence_id_value, bytes) =>
              match decode_uint_le 4 bytes with
              | None => None
              | Some (actual_sequence_id_value, bytes) =>
                  Some ({| disconnect_reason := disconnect_reason_value; expected_sequence_id := expected_sequence_id_value; actual_sequence_id := actual_sequence_id_value |}, bytes)
              end
          end
      end.

    Theorem encode_length : forall record, Datatypes.length (encode record) = 9.
    Proof.
      intros record. unfold encode.
      rewrite !length_app, !encode_uint_length, !encode_uint_le_length. reflexivity.
    Qed.

    Theorem decode_encode :
      forall record after, bounded record -> decode (encode record ++ after) = Some (record, after).
    Proof.
      intros record after bound.
      destruct bound as [bound_0 [bound_1 bound_2]].
      unfold decode, encode.
      rewrite <- !app_assoc.
      rewrite decode_encode_uint by exact bound_0.
      rewrite decode_encode_uint_le by exact bound_1.
      rewrite decode_encode_uint_le by exact bound_2.
      destruct record. reflexivity.
    Qed.

    Definition eq_dec : forall left right : t, {left = right} + {left <> right}.
    Proof. decide equality; solve [apply N.eq_dec]. Defined.

  End DisconnectMessage.

End BitnomialExchangePricefeedV4.
