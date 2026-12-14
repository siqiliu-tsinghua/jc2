module

public import J2.TwoFiftyFive.Triple.Proportion
public import J2.Check.Remainder
public import J2.Check.Projective

/-! # Coefficient slots for the centered clock systems -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial

open Check

variable {F : Type*} [Field F] {T D L G : Polynomial F} {r u c : F}

structure Profile where
  n : ℕ
  d : ℕ
  l : ℕ
  g : ℕ
  linear : Bool

def Profile.small (m : Profile) :=
  0 < m.n && m.n < 8 && m.d < 8 && m.l < 8 && m.g < 8

/-- The four blocks each have space for eight coefficients. Slot 32
is the root of the optional linear factor in the phase. -/
def slots (T D L G : Polynomial F) (r : F) (i : ℕ) : F :=
  if i < 8 then T.coeff i else if i < 16 then D.coeff (i-8)
  else if i < 24 then L.coeff (i-16) else if i < 32 then G.coeff (i-24) else r

def env (T D L G : Polynomial F) (r : F) : ℕ → F :=
  fun x => slots T D L G r (decode x)

def block (db : Book) (o k : ℕ) (center : Bool) : Series := fun i =>
  if k = i then [(1,1)] else
  if center && k-1 == i then [] else Series.ofBook db o k i

def axis (p : Bool) : Series :=
  if p then .diff .var (fun i => if i = 0 then atom 32 else []) else .const 1

def clock (t d l g : Series) :=
  ((((t.deriv.prod d).prod l).prod g).scalar 7).plus
    ((((t.prod d.deriv).prod l).prod g).scalar 3) |>.diff
    (((t.prod d).prod l.deriv).prod g) |>.diff
    ((((t.prod d).prod l).prod g.deriv).scalar 5)

def rows (m : Profile) (db : Book) :=
  clock (block db 0 m.n true) (block db 8 m.d false)
    (block db 16 m.l false) (block db 24 m.g false)

variable {m : Profile} {db : Book} {σ : ℕ → F}

theorem models_block {A : Polynomial F} {k o : ℕ} {center : Bool}
    (hf : A.Monic) (hd : A.natDegree = k) (hc : center = true → A.coeff (k-1) = 0)
    (hs : ∀ i ≤ k, value σ (label (o+i)) = A.coeff i)
    (hb : Holds σ db) (hu : db.all (fun x => x.2.1 == 1) = true) :
    ModelsCoeffs σ (block db o k center) A := by
  intro i
  rw [block]
  split
  next he =>
    rw [← he,← hd,hf.coeff_natDegree]
    simp [Check.eval,value_one]
  split
  next he =>
    rw [Bool.and_eq_true,beq_iff_eq] at he
    rw [← he.2,hc he.1]
    rfl
  exact ((ModelsCoeffs.slots hd.le hs).book hb hu) i

theorem models_axis (T D L G : Polynomial F) (r : F) (p : Bool) :
    ModelsCoeffs (env T D L G r) (axis p) (line r p) := by
  cases p
  · simpa only [axis,line,Bool.false_eq_true,ite_false,Int.cast_one,map_one] using
      ModelsCoeffs.const (env T D L G r) 1
  apply (ModelsCoeffs.var _).diff
  intro i
  simp only [coeff_C]
  split
  · exact eval_atom (slots T D L G r) (i := 32) (by decide)
  rfl

structure Model (m : Profile) (db : Book) (T D L G : Polynomial F) (r : F) : Prop where
  t : ModelsCoeffs (env T D L G r) (block db 0 m.n true) T
  d : ModelsCoeffs (env T D L G r) (block db 8 m.d false) D
  l : ModelsCoeffs (env T D L G r) (block db 16 m.l false) L
  g : ModelsCoeffs (env T D L G r) (block db 24 m.g false) G

theorem System.model (h : System m.n m.d m.l m.g m.linear T D L G r u c)
    (hs : m.small = true) (hb : Holds (env T D L G r) db)
    (hu : db.all (fun x => x.2.1 == 1) = true) : Model m db T D L G r := by
  simp only [Profile.small,Bool.and_eq_true,decide_eq_true_eq] at hs
  refine ⟨models_block h.mt h.dt (fun _ => h.center) ?_ hb hu,
    models_block h.md h.dd (by simp) ?_ hb hu, models_block h.ml h.dl (by simp) ?_ hb hu,
    models_block h.mg h.dg (by simp) ?_ hb hu⟩ <;>
    intro i hi <;> unfold env <;> rw [value_label _ (by omega)] <;>
    simp only [slots] <;> split_ifs <;> first | omega | (congr 1; omega)

theorem Model.clock (h : Model m db T D L G r) :
    ModelsCoeffs (env T D L G r) (rows m db) (bracket T D L G) := by
  have hh := (((((h.t.deriv.prod h.d).prod h.l).prod h.g).scalar 7).plus
    ((((h.t.prod h.d.deriv).prod h.l).prod h.g).scalar 3)).diff
    (((h.t.prod h.d).prod h.l.deriv).prod h.g)
  simpa only [rows,Triple.clock,bracket,Int.cast_ofNat,map_ofNat,mul_assoc] using
    hh.diff ((((h.t.prod h.d).prod h.l).prod h.g.deriv).scalar 5)

abbrev Step := ℕ × ℤ × Fact

def facts (steps : List Step) : Book := steps.map fun x => x.2.2

/-- A triangular substitution is supported by one nonconstant coefficient
of the clock, after the substitutions below it have been checked. -/
def triangular (p : ℕ) (m : Profile) : List Step → Bool
  | [] => true
  | (i,k,f)::rest =>
    0 < i && f.2.1 == 1 &&
    modZero p (minus (form f) (scaleSum k (rows m (facts rest) i))) && triangular p m rest

variable {p : ℕ} [CharP F p]

theorem System.triangular (h : System m.n m.d m.l m.g m.linear T D L G r u c)
    (hs : m.small = true) {steps : List Step} (he : Triple.triangular p m steps = true) :
    Holds (env T D L G r) (facts steps) ∧ (facts steps).all (fun x => x.2.1 == 1) = true := by
  induction steps with
  | nil => exact ⟨start _,rfl⟩
  | cons x rest ih =>
    obtain ⟨i,k,f⟩ := x
    simp only [Triple.triangular,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨hi,hf⟩,hm⟩,ht⟩ := he
    obtain ⟨hb,hu⟩ := ih ht
    refine ⟨hb.cons (f := f) ?_,by simp only [facts,List.map_cons,List.all_cons,hf,Bool.true_and]; exact hu⟩
    have hz := eval_modZero (σ := env T D L G r) hm
    have hw := (h.model hs hb hu).clock i
    rw [h.eqn,coeff_C,ite_eq_right hi.ne'] at hw
    rwa [eval_minus,eval_scaleSum,hw,mul_zero,sub_zero] at hz

theorem System.checked (h : System m.n m.d m.l m.g m.linear T D L G r u c)
    (hs : m.small = true) {steps : List Step} (he : Triple.triangular p m steps = true) :
    Model m (facts steps) T D L G r := by
  obtain ⟨hb,hu⟩ := h.triangular hs he
  exact h.model hs hb hu

end J2.TwoFiftyFive.Triple
