(* ======================================================================= *)
(* GeoFoot (GOAL 2, 2026-12-24): the generated body of                     *)
(* update_mario_geometry_inputs cut into its pieces, and the cell / walk   *)
(* checks GeoSquish.v uses, computed once on the twelve-unit link          *)
(* (geo_chk12, one vm_compute of ge12; kept apart so GeoSquish iterates).  *)
(*   gpc 0, 1   f32_find_wall_collision on m->pos                          *)
(*   ff_st      m->floorHeight = find_floor(m->pos[0..2], &m->floor)       *)
(*   null_st    floor NULL: vec3f_copy(m->pos, marioObj gfx.pos); ff again *)
(*   ceil_st    m->ceilHeight = vec3f_find_ceil(m->pos, m->floorHeight,    *)
(*                                               &m->ceil)                 *)
(*   gas_st, water  the two levels; then floor != NULL:                    *)
(*   t0..t2     floorAngle, terrainSoundAddend, input |= 8 (off floor)     *)
(*   sq_st      THE SQUISH TEST, the only `input |= 0x40`                  *)
(*   t4..t6     input |= 4, 0x200, 0x100                                   *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs.
From SM64.Generated Require mario.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv
  WMotRRequiresA.FpWalk WMotRRequiresA.UmiFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module M := SM64.Generated.mario.

Definition tMS : type := Tstruct M._MarioState noattr.
Definition tSf : type := Tstruct M._Surface noattr.
Definition em : expr := Etempvar M._m (tptr tMS).
Definition mf (f : ident) (ty : type) : expr := Efield (Ederef em tMS) f ty.
Definition mposa : expr := mf M._pos (tarray tfloat 3).
Definition mposp (i : Z) : expr := Ebinop Oadd mposa (Econst_int (Int.repr i) tint) (tptr tfloat).
Definition mpos (i : Z) : expr := Ederef (mposp i) tfloat.
Definition e_floor : expr := mf M._floor (tptr tSf).
Definition e_ceil : expr := mf M._ceil (tptr tSf).
Definition e_fh : expr := mf M._floorHeight tfloat.
Definition e_ch : expr := mf M._ceilHeight tfloat.
Definition e_in : expr := mf M._input tushort.
Definition nullp : expr := Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid).

Definition geo_pieces : list statement :=
  match fn_body M.f_update_mario_geometry_inputs with
  | Ssequence w1 (Ssequence w2 (Ssequence ff (Ssequence nb (Ssequence cl (Ssequence gas (Ssequence wat
      (Ssequence s12 (Sifthenelse c (Ssequence t0 (Ssequence t1 (Ssequence t2 (Ssequence sq
         (Ssequence t4 (Ssequence t5 t6)))))) el)))))))) =>
      [w1; w2; ff; nb; cl; gas; wat; s12; t0; t1; t2; sq; t4; t5; t6; el]
  | _ => []
  end.
Definition gpc (n : nat) : statement := nth n geo_pieces Sskip.

(* f32_find_wall_collision(&m->pos[0], &m->pos[1], &m->pos[2], offset, radius) *)
Definition wall_st (o r : float32) : statement :=
  Scall None
    (Evar M._f32_find_wall_collision
       (Tfunction [tptr tfloat; tptr tfloat; tptr tfloat; tfloat; tfloat] tint cc_default))
    [mposp 0; mposp 1; mposp 2; Econst_single o tfloat; Econst_single r tfloat].

(* m->floorHeight = find_floor(m->pos[0], m->pos[1], m->pos[2], &m->floor) *)
Definition ff_st (tx ty tz tr : ident) : statement :=
  Ssequence
    (Ssequence (Sset tx (mpos 0))
      (Ssequence (Sset ty (mpos 1))
        (Ssequence (Sset tz (mpos 2))
          (Scall (Some tr)
            (Evar M._find_floor
               (Tfunction [tfloat; tfloat; tfloat; tptr (tptr tSf)] tfloat cc_default))
            [Etempvar tx tfloat; Etempvar ty tfloat; Etempvar tz tfloat;
             Eaddrof e_floor (tptr (tptr tSf))]))))
    (Sassign e_fh (Etempvar tr tfloat)).

Definition gfxpos : expr :=
  match gpc 3 with
  | Ssequence _ (Sifthenelse _ (Ssequence (Ssequence _ (Scall _ _ [_; a])) _) _) => a
  | _ => Evar 1%positive tint
  end.
Lemma gfxpos_eq : gfxpos =
  Efield (Efield (Efield (Ederef (Etempvar M._t'45 (tptr (Tstruct M._Object noattr))) (Tstruct M._Object noattr))
      M._header (Tstruct M._ObjectNode noattr)) M._gfx (Tstruct M._GraphNodeObject noattr)) M._pos (tarray tfloat 3).
Proof. reflexivity. Qed.
Definition cp_st : statement :=
  Scall None (Evar M._vec3f_copy (Tfunction [tptr tfloat; tptr tfloat] (tptr tvoid) cc_default))
    [mposa; gfxpos].
Definition null_st : statement :=
  Ssequence (Sset M._t'41 e_floor)
    (Sifthenelse (Ebinop Oeq (Etempvar M._t'41 (tptr tSf)) nullp tint)
      (Ssequence
        (Ssequence (Sset M._t'45 (mf M._marioObj (tptr (Tstruct M._Object noattr)))) cp_st)
        (ff_st M._t'42 M._t'43 M._t'44 M._t'2))
      Sskip).

Definition ceil_st : statement :=
  Ssequence
    (Ssequence (Sset M._t'40 e_fh)
      (Scall (Some M._t'3)
        (Evar M._vec3f_find_ceil
           (Tfunction [tptr tfloat; tfloat; tptr (tptr tSf)] tfloat cc_default))
        [mposa; Etempvar M._t'40 tfloat; Eaddrof e_ceil (tptr (tptr tSf))]))
    (Sassign e_ch (Etempvar M._t'3 tfloat)).

Definition gas_st : statement :=
  Ssequence
    (Ssequence (Sset M._t'38 (mpos 0))
      (Ssequence (Sset M._t'39 (mpos 2))
        (Scall (Some M._t'4)
          (Evar M._find_poison_gas_level (Tfunction [tfloat; tfloat] tfloat cc_default))
          [Etempvar M._t'38 tfloat; Etempvar M._t'39 tfloat])))
    (Sset M._gasLevel (Etempvar M._t'4 tfloat)).

Definition bit0 : expr := Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 0) tint) tint.
Definition sfl (t : ident) : expr := Efield (Ederef (Etempvar t (tptr tSf)) tSf) M._flags tschar.
(* t'11 := floor->flags & 1 || (ceil && ceil->flags & 1) *)
Definition dyn_st : statement :=
  Ssequence (Sset M._t'24 e_floor)
    (Ssequence (Sset M._t'25 (sfl M._t'24))
      (Sifthenelse (Ebinop Oand (Etempvar M._t'25 tschar) bit0 tint)
        (Sset M._t'11 (Econst_int (Int.repr 1) tint))
        (Ssequence (Sset M._t'26 e_ceil)
          (Sifthenelse (Etempvar M._t'26 (tptr tSf))
            (Ssequence
              (Ssequence (Sset M._t'27 e_ceil)
                (Ssequence (Sset M._t'28 (sfl M._t'27))
                  (Sset M._t'11 (Ecast (Ebinop Oand (Etempvar M._t'28 tschar) bit0 tint) tbool))))
              (Sset M._t'11 (Ecast (Etempvar M._t'11 tint) tbool)))
            (Sset M._t'11 (Ecast (Econst_int (Int.repr 0) tint) tbool)))))).
Definition edist : expr := Etempvar M._ceilToFloorDist tfloat.
Definition c0f : expr := Econst_single (Float32.of_bits (Int.repr 0)) tfloat.
Definition c150f : expr := Econst_single (Float32.of_bits (Int.repr 1125515264)) tfloat.
Definition gap_st : statement :=
  Ssequence
    (Ssequence (Sset M._t'22 e_ch)
      (Ssequence (Sset M._t'23 e_fh)
        (Sset M._ceilToFloorDist
          (Ebinop Osub (Etempvar M._t'22 tfloat) (Etempvar M._t'23 tfloat) tfloat))))
    (Ssequence
      (Sifthenelse (Ebinop Ole c0f edist tint)
        (Sset M._t'10 (Ecast (Ebinop Ole edist c150f tint) tbool))
        (Sset M._t'10 (Econst_int (Int.repr 0) tint)))
      (Sifthenelse (Etempvar M._t'10 tint)
        (Ssequence (Sset M._t'21 e_in)
          (Sassign e_in
            (Ebinop Oor (Etempvar M._t'21 tushort) (Econst_int (Int.repr 64) tint) tint)))
        Sskip)).
Definition sq_st : statement :=
  Ssequence dyn_st (Sifthenelse (Etempvar M._t'11 tint) gap_st Sskip).

Definition wo1 : float32 := Float32.of_bits (Int.repr 1114636288).
Definition wr1 : float32 := Float32.of_bits (Int.repr 1112014848).
Definition wo2 : float32 := Float32.of_bits (Int.repr 1106247680).
Definition wr2 : float32 := Float32.of_bits (Int.repr 1103101952).

Definition warp_st : statement :=
  Scall None (Evar M._level_trigger_warp (Tfunction [tptr tMS; tint] tshort cc_default))
    [em; Econst_int (Int.repr 18) tint].

Definition floor_br : statement :=
  Ssequence (gpc 8) (Ssequence (gpc 9) (Ssequence (gpc 10) (Ssequence sq_st
    (Ssequence (gpc 12) (Ssequence (gpc 13) (gpc 14)))))).

(* THE BODY, as generated, is these pieces *)
Lemma geo_body_eq : fn_body M.f_update_mario_geometry_inputs =
  Ssequence (wall_st wo1 wr1) (Ssequence (wall_st wo2 wr2)
    (Ssequence (ff_st M._t'46 M._t'47 M._t'48 M._t'1)
      (Ssequence null_st (Ssequence ceil_st (Ssequence gas_st (Ssequence (gpc 6)
        (Ssequence (Sset M._t'12 e_floor)
          (Sifthenelse (Ebinop One (Etempvar M._t'12 (tptr tSf)) nullp tint)
             floor_br warp_st)))))))).
Proof. reflexivity. Qed.

(* the piece that sets m->waterLevel, and the poison-gas test (the only
   writer of INPUT_IN_POISON_GAS) *)
Definition e_wl : expr := mf M._waterLevel tshort.
Definition wat_st : statement :=
  Ssequence
    (Ssequence (Sset M._t'36 (mpos 0))
      (Ssequence (Sset M._t'37 (mpos 2))
        (Scall (Some M._t'5)
          (Evar M._find_water_level (Tfunction [tfloat; tfloat] tfloat cc_default))
          [Etempvar M._t'36 tfloat; Etempvar M._t'37 tfloat])))
    (Sassign e_wl (Etempvar M._t'5 tfloat)).
Lemma wat_eq : gpc 6 = wat_st.
Proof. reflexivity. Qed.
Definition c100f : expr := Econst_single (Float32.of_bits (Int.repr 1120403456)) tfloat.
Definition gasx : statement := match gpc 14 with Ssequence _ (Sifthenelse _ x _) => x | _ => Sskip end.
Lemma gast_eq : gpc 14 =
  Ssequence (Sset M._t'13 (mpos 1))
    (Sifthenelse (Ebinop Olt (Etempvar M._t'13 tfloat)
                    (Ebinop Osub (Etempvar M._gasLevel tfloat) c100f tfloat) tint) gasx Sskip).
Proof. reflexivity. Qed.

(* the calls of the rest that leave memory as it was, whatever the arguments *)
Definition geo_ids : list ident :=
  [M._atan2s; M._find_water_level; M._mario_get_terrain_sound_addend; M._mario_floor_is_slippery].
Definition geo_ok (a : expr) (al : list expr) : bool := is_call geo_ids a.

(* the cells the rest writes: input, waterLevel, floorAngle, terrainSoundAddend *)
Definition geo_cells : list (Z * Z) := [(2, 2); (118, 2); (116, 2); (20, 4)].
(* ... and after the waterLevel store *)
Definition geo_cells2 : list (Z * Z) := [(2, 2); (116, 2); (20, 4)].

Definition cell_is (ge : genv) (a : expr) (d s : Z) : bool :=
  match lv_cell ge M._m a with Some (d', s') => Z.eqb d' d && Z.eqb s' s | None => false end.
Definition fld_is (ge : genv) (a : expr) (d : Z) : bool :=
  match mfield ge M._m a with Some (d', _) => Z.eqb d' d | None => false end.

(* the pieces walked by UmiFoot's footprint / input-bits walks *)
Definition geo_rest : list statement := [gpc 6; gpc 8; gpc 9; gpc 10; gpc 12; gpc 13; gpc 14].

Definition geo_walks (ge : genv) : bool :=
  forallb (fpx_chk ge M._m geo_cells [] geo_ok) geo_rest
  && forallb (ib_chk ge M._m KS [] geo_ok) geo_rest
  && forallb (ib_chk ge M._m KA [] geo_ok) geo_rest
  && forallb (ib_chk ge M._m KT [] geo_ok) geo_rest
  && forallb (ib_chk ge M._m KG [] geo_ok) [gpc 6; gpc 8; gpc 9; gpc 10; gpc 12; gpc 13]
  && forallb (fpx_chk ge M._m geo_cells2 [] geo_ok) [gpc 8; gpc 9; gpc 10; gpc 12; gpc 13; gpc 14]
  && cell_is ge e_wl 118 2
  && cell_is ge (mpos 0) 60 4 && cell_is ge (mpos 1) 64 4 && cell_is ge (mpos 2) 68 4
  && cell_is ge e_floor 104 4 && cell_is ge e_ceil 100 4
  && cell_is ge e_fh 112 4 && cell_is ge e_ch 108 4 && cell_is ge e_in 2 2
  && fld_is ge mposa 60.

Lemma geo_strt : forallb strt geo_rest = true.
Proof. vm_compute. reflexivity. Qed.

(* a temp these pieces do not set *)
Fixpoint nset (x : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ => true
  | Sset y _ => negb (Pos.eqb y x)
  | Scall o _ _ => match o with Some y => negb (Pos.eqb y x) | None => true end
  | Ssequence a b => nset x a && nset x b
  | Sifthenelse _ a b => nset x a && nset x b
  | _ => false
  end.
Lemma nset_ok : forall ge x e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> nset x s = true -> le' ! x = le ! x.
Proof.
  intros ge x e le m s t le' m' out H. induction H; intros Hs; cbn [nset] in Hs; try discriminate Hs; auto.
  - apply negb_true_iff, Pos.eqb_neq in Hs. rewrite PTree.gso; [reflexivity | congruence].
  - destruct optid as [y |]; cbn [set_opttemp]; [| reflexivity].
    apply negb_true_iff, Pos.eqb_neq in Hs. rewrite PTree.gso; [reflexivity | congruence].
  - apply andb_true_iff in Hs as [Ha Hb]. rewrite (IHexec_stmt2 Hb). exact (IHexec_stmt1 Ha).
  - apply andb_true_iff in Hs as [Ha _]. exact (IHexec_stmt Ha).
  - apply andb_true_iff in Hs as [Ha Hb]. apply IHexec_stmt. destruct b; assumption.
Qed.
Lemma gas_nset : forallb (nset M._gasLevel) (sq_st :: geo_rest) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma geo_chk12 : match ge12 with Some ge => geo_walks ge | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
