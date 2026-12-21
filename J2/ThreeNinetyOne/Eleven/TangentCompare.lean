module

public import J2.ThreeNinetyOne.Eleven.TangentRules
public import J2.ThreeNinetyOne.Eleven.TangentThree
public import J2.ThreeNinetyOne.Eleven.TangentSeventeen

/-! # The normalized system contradicts the two matrix certificates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

/-- Equations at the chosen normalization, with all residues fixed. -/
structure Normal (O : ValuationSubring K) (small : Bool) (h : K[X]) (v z c e : K) : Prop where
  unit : h.coeff 0 = 1
  first : h.coeff 1 = 6
  root : ∀ i < 49, Red O (h.coeff i) (seed small i).c
  rv : Red O v 1
  rz : Red O z 2
  rc : Red O c 4
  re : Red O e 0
  eqns : ∀ i < 67, rows h.coeff 1 v z c e i = 0

def param (small : Bool) (h : K[X]) := if small then h.coeff 2 - 1 else 0

def shift (small : Bool) (h : K[X]) := h.coeff 7 - (if small then 1 else 5)

def errors (small : Bool) (h : K[X]) (v z c e p q : K) (i : ℕ) : K :=
  if i = 0 then 7
  else if i = 1 then p^2
  else if i = 2 then p*q
  else if i = 3 then q^3
  else if i < 51 then h.coeff (i-2) - (seed small (i-2)).ref p q
  else if i = 51 then v - (vel small).ref p q
  else if i = 52 then z - (gap small).ref p q
  else if i = 53 then c - (col small).ref p q
  else e - invCol.ref p q

variable {small : Bool} {x : ℕ → ResidueField O}

theorem seed_zero (small : Bool) : seed small 0 = ((1:ℕ):Layer) := by cases small <;> rfl
theorem seed_first (small : Bool) : seed small 1 = ((6:ℕ):Layer) := by cases small <;> rfl
theorem seed_second : seed true 2 = ⟨1,1,0,0,axis 4⟩ := by rfl
theorem seed_seventh (small : Bool) :
    seed small 7 = ⟨if small then 1 else 5,0,1,0,axis 9⟩ := by cases small <;> rfl

theorem Normal.left (y : Normal O small h v z c e) : Red O (param small h) 0 := by
  have hr := y.root 2 (by decide)
  cases small
  · exact Red.zero O
  rw [seed_second] at hr
  simpa [param] using hr.sub (Red.one O)

theorem Normal.right (y : Normal O small h v z c e) : Red O (shift small h) 0 := by
  have hr := y.root 7 (by decide)
  rw [seed_seventh] at hr
  cases small
  · simpa [shift] using hr.sub (Red.nat O 5)
  simpa [shift] using hr.sub (Red.one O)

theorem errors_fixed (h : K[X]) (v z c e : K) (small : Bool)
    (hi : 67 ≤ i) (hi' : i < if small then 69 else 70) :
    fixedIndex small i < 55 ∧
      errors small h v z c e (param small h) (shift small h) (fixedIndex small i) = 0 := by
  cases small <;> simp only [Bool.false_eq_true,↓reduceIte] at hi' <;>
    interval_cases i <;>
    norm_num [errors,fixedIndex,seed_seventh,seed_second,Layer.ref,param,shift]

variable {fr : Frame O p q d 55 x}

theorem Frame.track (fr : Frame O p q d 55 x) {r : Layer} (ha : Red O a r.c)
    (hi : i < 55) (ha' : r.lin = Tangent.axis i) (hr : Red O (d*(a-r.ref p q)) (x i)) :
    Tracks fr r a :=
  ⟨ha,_,by rw [ha']; exact Packs.axis x hi,hr⟩

theorem Normal.track_seed (y : Normal O small h v z c e) (fr : Frame O p q d 55 x)
    (hr : ∀ i < 55, Red O (d*errors small h v z c e p q i) (x i)) :
    Match (Tracks fr) 49 (seed small) h.coeff := by
  intro i hi
  by_cases hl : 2 ≤ i
  · apply fr.track (y.root i hi) (by omega : i+2 < 55)
    · simp [seed,hl]
    simpa only [errors,show i+2 ≠ 0 by omega,show i+2 ≠ 1 by omega,show i+2 ≠ 2 by omega,
      show i+2 ≠ 3 by omega,show i+2 < 51 by omega,↓reduceIte,Nat.add_sub_cancel]
      using hr (i+2) (by omega)
  interval_cases i
  · rw [seed_zero,y.unit]
    simpa using fr.num 1
  rw [seed_first,y.first]
  simpa using fr.num 6

variable [CharP (ResidueField O) 7]

theorem Normal.track_rows (y : Normal O small h v z c e) (fr : Frame O p q d 55 x)
    (hr : ∀ i < 55, Red O (d*errors small h v z c e p q i) (x i)) :
    ∀ i < 67, Tracks fr (table small i) 0 := by
  have hv : Tracks fr (vel small) v := by
    refine fr.track (by simpa [vel] using y.rv) (by decide : 51 < 55) rfl ?_
    exact hr 51 (by decide)
  have hz : Tracks fr (gap small) z := by
    refine fr.track (by simpa [gap] using y.rz) (by decide : 52 < 55) rfl ?_
    exact hr 52 (by decide)
  have hc : Tracks fr (col small) c := by
    refine fr.track (by simpa [col] using y.rc) (by decide : 53 < 55) rfl ?_
    exact hr 53 (by decide)
  have he : Tracks fr invCol e := by
    refine fr.track (by simpa [invCol] using y.re) (by decide : 54 < 55) rfl ?_
    exact hr 54 (by decide)
  intro i hi
  have ht := fr.rules.all_rows (y.track_seed fr hr) (fr.num 1) hv hz hc he i hi
  simpa only [table,hi,↓reduceIte,Nat.cast_one,y.eqns i hi] using ht

theorem Normal.impossible [CharZero K] [IsAlgClosed K] (y : Normal O small h v z c e) : False := by
  let p := param small h
  let q := shift small h
  let w (i : Fin 55) := errors small h v z c e p q i
  obtain ⟨d,_,hm,i,hi⟩ := weighted O w (fun _ => 1) (fun _ => Nat.one_pos)
    ⟨0,show (7:K) ≠ 0 by norm_num⟩
  simp only [pow_one] at hm hi
  let W (j : Fin 55) : O := ⟨w j*d,hm j⟩
  let x (j : ℕ) := if hj : j < 55 then residue O (W ⟨j,hj⟩) else 0
  have hx (j : ℕ) (hj : j < 55) : Red O (d*errors small h v z c e p q j) (x j) :=
    ⟨W ⟨j,hj⟩,mul_comm _ _,by simp [x,hj]⟩
  have fr : Frame O p q d 55 x :=
    ⟨by decide,y.left,y.right,hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),hx 3 (by decide)⟩
  have ht (j : ℕ) (hj : j < if small then 69 else 70) : Tracks fr (table small j) 0 := by
    by_cases hk : j < 67
    · exact y.track_rows fr hx j hk
    obtain ⟨hl,hv⟩ := errors_fixed h v z c e small (by omega : 67 ≤ j) hj
    have hz := (hx _ hl).of_eq_zero (by rw [hv,mul_zero])
    simpa only [table,hk,↓reduceIte] using fr.axis hl hz
  have hzero : ∀ j < 55, x j = 0 := by
    cases small
    · exact Seventeen.trivial_kernel ht
    exact Three.trivial_kernel ht
  have hi' := hzero i i.isLt
  simp [x,i.isLt,show W i = 1 from Subtype.ext hi] at hi'

end Tangent

end J2.ThreeNinetyOne.Eleven
