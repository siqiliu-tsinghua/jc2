module

public import J2.Good.Horner

/-! # A scale realizing the least weighted valuation -/

@[expose] public section
noncomputable section
namespace J2.Good
open IsLocalRing

variable {K : Type*} [Field K] [IsAlgClosed K] {O : ValuationSubring K}

/-- Factor out a common infinitesimal, with prescribed positive weights.
One coefficient at the new scale is exactly one. -/
theorem initial {ι : Type*} [Fintype ι] (x : ι → O) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hz : ∀ i, residue O (x i) = 0) (hne : ∃ i, x i ≠ 0) :
    ∃ (ρ : O) (v : ι → O), ρ ≠ 0 ∧ residue O ρ = 0 ∧
      (∀ i, x i = ρ^(w i)*v i) ∧ ∃ i, v i = 1 := by
  have he : ∃ i, O.subtype (x i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,fun e => hi (O.subtype_injective (by rwa [map_zero]))⟩
  obtain ⟨d,hd,hm,i,hi⟩ := weighted O (fun i => O.subtype (x i)) w hw he
  have h : d ∉ O := by
    intro h
    have hi' : x i*(⟨d,h⟩ : O)^(w i) = 1 := Subtype.ext hi
    have hh := congrArg (residue O) hi'
    rw [map_mul,hz,zero_mul,map_one] at hh
    exact zero_ne_one hh
  obtain ⟨ρ,hρ,hr⟩ := Red.reciprocal h
  let v (i : ι) : O := ⟨_,hm i⟩
  refine ⟨ρ,v,?_,hr,?_,i,Subtype.ext hi⟩
  · intro e
    exact inv_ne_zero hd (hρ.symm.trans (by rw [e];rfl))
  intro j
  apply O.subtype_injective
  rw [map_mul,map_pow,show O.subtype ρ = d⁻¹ from hρ,
    show O.subtype (v j) = O.subtype (x j)*d^(w j) from rfl,mul_left_comm,
    ← mul_pow,inv_mul_cancel₀ hd,one_pow,mul_one]

/-- Coordinates of weight zero pass through without taking part in choosing the scale. -/
theorem initial_nonnegative {ι : Type*} [Fintype ι] (x : ι → O) (w : ι → ℕ)
    (hz : ∀ i, 0 < w i → residue O (x i) = 0) (hne : ∃ i, 0 < w i ∧ x i ≠ 0) :
    ∃ (ρ : O) (v : ι → O), ρ ≠ 0 ∧ residue O ρ = 0 ∧
      (∀ i, x i = ρ^(w i)*v i) ∧ ∃ i, 0 < w i ∧ v i = 1 := by
  obtain ⟨i,hi,hn⟩ := hne
  let I := {i // 0 < w i}
  obtain ⟨ρ,v,hρ,hr,h,j,hj⟩ := initial (fun i : I => x i.val) (fun i => w i.val)
    (fun i => i.property) (fun i => hz _ i.property) ⟨⟨_,hi⟩,hn⟩
  refine ⟨ρ,fun i => if h : 0 < w i then v ⟨i,h⟩ else x i,hρ,hr,?_,j.val,j.property,?_⟩
  · intro k
    dsimp only
    split
    · rename_i hk
      exact h ⟨k,hk⟩
    rename_i hk
    rw [show w k = 0 by omega,pow_zero,one_mul]
  · dsimp only
    rw [dite_eq_left j.property]
    exact hj

theorem initial_on {ι : Type*} (x : ι → O) (w : ι → ℕ)
    (s : Finset ι) (hs : ∀ i, i ∉ s → x i = 0)
    (hz : ∀ i, 0 < w i → residue O (x i) = 0) (hne : ∃ i, 0 < w i ∧ x i ≠ 0) :
    ∃ (ρ : O) (v : ι → O), ρ ≠ 0 ∧ residue O ρ = 0 ∧
      (∀ i, x i = ρ^(w i)*v i) ∧ ∃ i, 0 < w i ∧ v i = 1 := by
  classical
  obtain ⟨i,hi,hn⟩ := hne
  have hm : i ∈ s := by_contra fun h => hn (hs _ h)
  obtain ⟨ρ,v,hρ,hr,h,j,hj⟩ := initial_nonnegative
    (fun i : s => x i.val) (fun i => w i.val) (fun i => hz _)
    ⟨⟨_,hm⟩,hi,hn⟩
  refine ⟨ρ,fun i => if h : i ∈ s then v ⟨i,h⟩ else 0,hρ,hr,?_,j.val,hj.1,?_⟩
  · intro k
    dsimp only
    split
    · rename_i hk
      exact h ⟨k,hk⟩
    rename_i hk
    rw [hs _ hk,mul_zero]
  · dsimp only
    rw [dite_eq_left j.property]
    exact hj.2

end J2.Good
