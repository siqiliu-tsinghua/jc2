module

public import J2.Octuple363.Axes
public import J2.Octuple363.Reduce

/-! # Simultaneous projective specialization of the angular rows -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {T U : Charts K} {u v : K}

open Good IsLocalRing
variable {A : ValuationSubring K} {R : Charts (ResidueField A)}


theorem Active.resize {c : Bool} (h : Active c T) (hu : u ≠ 0) (hv : v ≠ 0) :
    Active c (resize u v T) := by
  obtain ⟨t,k,m,hm,hf,ht⟩ := h
  refine ⟨t,k,m,hm,hf,?_⟩
  rw [resize_at]
  exact mul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hu)) (pow_ne_zero _ hv)

theorem Scheme.project [IsAlgClosed K] (h : Scheme T) (ha : T 0 5 0 ≠ 0)
    (hb : T 0 1 4 ≠ 0) (A : ValuationSubring K) :
    ∃ R : Charts (ResidueField A), Scheme R ∧ Active true R ∧ Active false R := by
  obtain ⟨u,hu,hm,i,he⟩ := weighted A (fun i : Fin 16 × Fin 9 => T i.1 (i.2+1:ℕ) 0)
    (fun i => (i.2:ℕ)+1) (by intro i; omega) ⟨(0,4),ha⟩
  let U := Octuple363.resize u 1 T
  have hn : U 0 1 4 ≠ 0 := by
    simp [U,resize_at,hb,hu]
  obtain ⟨v,_,hl,j,hf⟩ := weighted A
    (fun j : Fin 16 × Fin 10 × Fin 6 => U j.1 j.2.1 (j.2.2+1:ℕ))
    (fun j => (j.2.2:ℕ)+1) (by intro i; omega) ⟨(0,1,3),hn⟩
  let V := Octuple363.resize 1 v U
  have hs : Scheme V := (h.resize u 1).resize 1 v
  have hr (t k m : ℕ) (h₆ : m ≤ 6) : V t k m ∈ A := by
    by_cases h₀ : V t k m = 0
    · rw [h₀]; exact A.zero_mem
    obtain ⟨ht,hk⟩ := (hs.sparse t k m h₆ h₀).small h₆
    cases m with
    | succ m =>
      simpa [V,resize_at] using hl (⟨t,by omega⟩,⟨k,by omega⟩,⟨m,by omega⟩)
    | zero =>
      cases k with
      | succ k =>
        simpa [U,V,resize_at] using hm (⟨t,by omega⟩,⟨k,by omega⟩)
      | zero =>
        have hh : t ≤ 14 := by
          by_contra hh
          have hc := hs.sparse _ _ _ h₆ h₀
          simp [Cell,show t ≠ 0 by omega,show t ≠ 1 by omega,show ¬ t ≤ 10 by omega,hh] at hc
        rw [hs.origin hh]
        exact A.one_mem
  choose! R hd using fun t k m h₆ => Red.exists_of_mem (hr t k m h₆)
  have hd' : RedChart A V R := hd
  refine ⟨R,hd'.transfer hs,?_,?_⟩
  · refine ⟨i.1,(i.2:ℕ)+1,0,by decide,by simp [Focus],?_⟩
    exact ((hd _ _ _ (by decide)).eq (Red.one _) (by simpa [V,U,resize_at] using he)).trans_ne
      one_ne_zero
  refine ⟨j.1,j.2.1,(j.2.2:ℕ)+1,by omega,by simp [Focus],?_⟩
  exact ((hd _ _ _ (by omega)).eq (Red.one _) (by simpa [V,resize_at] using hf)).trans_ne
    one_ne_zero

end J2.Octuple363
