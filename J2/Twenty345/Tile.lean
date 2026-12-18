module

public import J2.Twenty345.Separated
public import J2.TwoFiftyFive.Triple.Verify

/-! # Checking triangular substitutions for the separated sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Check
open TwoFiftyFive

/-- The last block records the phase numerator, of degree at most two. -/
structure Layout where
  n : ℕ
  d : ℕ
  l : ℕ
  k : ℕ

def Layout.small (m : Layout) :=
  0 < m.n && m.n < 8 && m.d < 8 && m.l < 8 && m.k < 8

def Layout.rows (m : Layout) (db : Book) :=
  clock (block db 0 m.n (m.n != 5)) (block db 8 m.d false)
    (block db 16 m.l false) (.const 1)

def Layout.product (m : Layout) (db : Book) :=
  (((block db 24 m.k false).pow 7).prod ((block db 8 m.d false).pow 4)).prod
    (block db 16 m.l false)

variable {F : Type*} [Field F] {T D L E : Polynomial F} {u : F}
    {m : Layout} {db : Book}

structure View (m : Layout) (db : Book) (T D L E : Polynomial F) : Prop where
  t : ModelsCoeffs (env T D L E 0) (block db 0 m.n (m.n != 5)) T
  d : ModelsCoeffs (env T D L E 0) (block db 8 m.d false) D
  l : ModelsCoeffs (env T D L E 0) (block db 16 m.l false) L
  e : ModelsCoeffs (env T D L E 0) (block db 24 m.k false) E

theorem Tile.view (h : Tile m.n m.d m.l m.k T D L E u)
    (hs : m.small = true) (hb : Holds (env T D L E 0) db)
    (hu : db.all (fun x => x.2.1 == 1) = true) : View m db T D L E := by
  simp only [Layout.small,Bool.and_eq_true,decide_eq_true_eq] at hs
  refine ⟨models_block h.mt h.dt (fun he => h.center (by simpa using he)) ?_ hb hu,
    models_block h.md h.dd (by simp) ?_ hb hu, models_block h.ml h.dl (by simp) ?_ hb hu,
    models_block h.me h.de (by simp) ?_ hb hu⟩ <;>
    intro i hi <;> unfold env <;> rw [value_label _ (by omega)] <;>
    simp only [slots] <;> split_ifs <;> first | omega | (congr 1; omega)

theorem View.clock (h : View m db T D L E) :
    ModelsCoeffs (env T D L E 0) (m.rows db) (bracket T D L 1) := by
  have g : ModelsCoeffs (env T D L E 0) (.const 1) 1 := by
    simpa only [Int.cast_one,map_one] using ModelsCoeffs.const (env T D L E 0) 1
  have hh := (((((h.t.deriv.prod h.d).prod h.l).prod g).scalar 7).plus
    ((((h.t.prod h.d.deriv).prod h.l).prod g).scalar 3)).diff
    (((h.t.prod h.d).prod h.l.deriv).prod g)
  simpa only [Layout.rows,Triple.clock,Triple.bracket,Int.cast_ofNat,map_ofNat,mul_assoc] using
    hh.diff ((((h.t.prod h.d).prod h.l).prod g.deriv).scalar 5)

def Layout.triangular (m : Layout) : List Step → Bool
  | [] => true
  | (i,k,f)::rest =>
    0 < i && f.2.1 == 1 &&
    modZero 5 (minus (form f) (scaleSum k (m.rows (facts rest) i))) && m.triangular rest

variable [CharP F 5]

theorem Tile.steps (h : Tile m.n m.d m.l m.k T D L E u)
    (hs : m.small = true) {steps : List Step} (he : m.triangular steps = true) :
    Holds (env T D L E 0) (facts steps) ∧ (facts steps).all (fun x => x.2.1 == 1) = true := by
  induction steps with
  | nil => exact ⟨start _,rfl⟩
  | cons x rest ih =>
    obtain ⟨i,k,f⟩ := x
    simp only [Layout.triangular,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨hi,hf⟩,hm⟩,ht⟩ := he
    obtain ⟨hb,hu⟩ := ih ht
    refine ⟨hb.cons (f := f) ?_,by simp only [facts,List.map_cons,List.all_cons,hf,Bool.true_and]; exact hu⟩
    have hz := eval_modZero (σ := env T D L E 0) hm
    have hw := (h.view hs hb hu).clock i
    rw [h.clock,coeff_C,ite_eq_right hi.ne'] at hw
    rwa [eval_minus,eval_scaleSum,hw,mul_zero,sub_zero] at hz

end J2.Twenty345
