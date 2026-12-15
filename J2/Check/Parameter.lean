module

public import J2.Check.Projective
public import J2.Good.Root

/-! # Weighted reduction with a fixed parameter -/

@[expose] public section
noncomputable section
namespace J2.Check
open IsLocalRing

variable {K : Type*} [Field K] [IsAlgClosed K] {σ : ℕ → K} {A : ValuationSubring K}
    {x k : ℕ} {l : List ℕ} {w : ℕ → ℕ} {ps : List Sum} {u : ResidueField A}

/-- Normalize the positive-weight coordinates while retaining an integral parameter
of weight zero with its prescribed residue. -/
theorem Zeroes.project_parameter (h : Zeroes σ ps)
    (hp : x.Prime) (hw : w x = 0) (hr : Good.Red A (value σ x) u)
    (hl : ∀ i ∈ l, Nat.Prime i ∧ 0 < w i)
    (hg : ∀ s ∈ ps, sameWeight (x::l) w k s = true)
    (hn : ∃ i ∈ l, value σ i ≠ 0) :
    ∃ ρ : ℕ → ResidueField A, Zeroes ρ ps ∧ value ρ x = u ∧ ∃ i ∈ l, value ρ i ≠ 0 := by
  classical
  obtain ⟨a,ha,he⟩ := hr
  have hx : x ∉ l := fun h => (hl _ h).2.ne' hw
  let I := {i // i ∈ l}
  let _ : Fintype I := Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)
  obtain ⟨d,_,hd,i,hi⟩ := Good.weighted A (fun i : I => value σ i.val)
    (fun i => w i.val) (fun i => (hl _ i.property).2)
    (by obtain ⟨j,hj,hv⟩ := hn; exact ⟨⟨j,hj⟩,hv⟩)
  let b : I → A := fun j => ⟨value σ j.val*d^w j.val,hd j⟩
  let τ : ℕ → A := fun j => if hj : j ∈ l then b ⟨j,hj⟩ else a
  have hu (j : ℕ) (hj : j ∈ l) : value τ j = b ⟨j,hj⟩ := by
    rw [value_prime _ (hl j hj).1]
    exact dite_eq_left hj
  have hv : value τ x = a := by simp [value_prime _ hp,τ,hx]
  have hm : ∀ j ∈ x::l, value (A.subtype ∘ τ) j = value σ j*d^w j := by
    intro j hj
    rw [← map_value]
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [hv,hw,pow_zero,mul_one]
      exact ha
    rw [hu _ hj]
    rfl
  refine ⟨residue A ∘ τ,?_,by rw [← map_value,hv,he],i.val,i.property,?_⟩
  · intro s hs
    have he' := sameWeight_eval hm (hg s hs) (h s hs)
    have hz : eval τ s = 0 := A.subtype_injective (by rw [map_eval,map_zero,he'])
    rw [← map_eval,hz,map_zero]
  rw [← map_value,hu _ i.property,show b i = 1 from Subtype.ext hi,map_one]
  exact one_ne_zero

end J2.Check
