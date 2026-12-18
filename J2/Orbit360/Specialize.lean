module

public import J2.Orbit360.Near
public import J2.Orbit360.Obstruction

/-! # From a mixed octic to the one-site or three-site obstruction -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

open Board

structure Failure {ι : Type*} (V : Finset ι) (Y v : ι → K) (z : K) : Prop where
  root : angle z = 0
  cubes : ∀ i ∈ V, 12*v i^3 = scalarJ z*bary V Y i
  relation : let B := factors V fun i => (Y i)⁻¹
             let m := moment V (fun i => (Y i)⁻¹) (bary V Y) v
             obstruction z (B.coeff 1) (B.coeff 2) (B.coeff 3) (B.coeff 4) (m 2) (m 3) (m 4) = 0

variable {P Q U : Plane K} {J γ δ : K} {v : K → K} {Z : ResidueField O}

theorem amplitudes_red [CharP (ResidueField O) 19] (h : Nest f u S T x y t a d c)
    (hv : Amplitudes u (t*O.subtype d*O.subtype b) J v U)
    (hJ : Red O J Z) (hb : residue O b ≠ 0) :
    let Y := position y (residue O b)
    ∃ w : K → ResidueField O, (∀ i ∈ u ∩ T, 12*w i^3 = Z*bary (u ∩ T) Y i) ∧
      ∀ n, 2 ≤ n → n ≤ 4 → Red O (entry U n 3)
        (moment (u ∩ T) (fun i => (Y i)⁻¹) (bary (u ∩ T) Y) w n) := by
  let Y := position y (residue O b)
  let μ (i : K) := if i ∈ T then bary (u ∩ T) Y i else 0
  have hμ (i) (hi : i ∈ u) : Red O (mass u i) (μ i) := by
    unfold μ
    split
    · rename_i ht; exact h.near hi ht hb
    rename_i ht; exact h.far hi ht
  have hn : (12:ResidueField O) ≠ 0 := nz19 12 (by decide)
  have ha (i) (hi : i ∈ u) : ∃ z, Red O (v i) z ∧ 12*z^3 = Z*μ i := by
    obtain ⟨z,hz,he⟩ := ((hJ.mul (hμ i hi)).divide (Red.ofNat O 12) hn _ (hv.cube i hi)).root
      (by decide)
    exact ⟨z,hz,by rw [he,mul_div_cancel₀ _ hn]⟩
  choose! w hw hw' using ha
  refine ⟨w,fun i hi => ?_,fun n hn hm => ?_⟩
  · obtain ⟨hi,ht⟩ := Finset.mem_inter.mp hi
    simpa only [μ,ite_eq_left ht] using hw' i hi
  rw [hv.values _ hn hm,moment,moment,← Finset.sum_ite_mem]
  refine sum_red fun i hi => ?_
  have hx := ((hμ i hi).mul (hw i hi)).mul ((h.inverse hi b).pow n)
  by_cases ht : i ∈ T <;> simpa only [μ,ht,↓reduceIte,zero_mul] using hx

theorem Octic.specialize [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 19]
    (g : Octic P Q f J γ δ) (hd : J2.x K^4 ∣ Q^3-P^4)
    (h : Nest f u S T x y t a d c) (hq : q ≠ 0) :
    ∃ v z, Failure (u ∩ T) (position y q) v z := by
  obtain ⟨s,hs⟩ := residue_surjective q
  obtain ⟨E,G,U,L,A,J,D,z,p,e,v,hp,hl,hv⟩ := g.normalized h.mixed h.light hd
    (t*O.subtype d*O.subtype s)
  have hb := h.polynomial s
  have hf : (factors u (t*O.subtype d*O.subtype s/·)).coeff 0 = 1 := by
    simp [coeff_zero_eq_eval_zero,factors,eval_prod]
  obtain ⟨_,_,hr⟩ := Board.reduce hp hl hf O (fun n => (hb.coeff n).mem)
  obtain ⟨w,hw,hm⟩ := amplitudes_red h hv hr.jac (show residue O s ≠ 0 by rwa [hs])
  obtain ⟨z,hz,hJ,he⟩ := hr.read hb hm
  rw [hr.jac.unique hJ,hs] at hw
  rw [hs] at he
  exact ⟨w,z,hz,hw,he⟩

end J2.Orbit360
