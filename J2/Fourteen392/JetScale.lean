module

public import J2.Fourteen392.Joined
public import J2.Good.Projective

/-! # 同时缩放七个系数和两个标量 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good IsLocalRing Orbit360
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {A S B : K[X]} {a z t d h η J s j₀ j₁ z₀ z₁ : K} {g k M w : ℕ → K}
    {A₀ S₀ : Polynomial (ResidueField O)} {a₀ z' t₀ d₀ h₀ η₀ J₀ : ResidueField O}
    {g₀ k₀ M₀ w₀ : ℕ → ResidueField O}

set_option maxHeartbeats 900000 in
theorem LinearJet.smul (hl : LinearJet z J t d g w k) (s : K) :
    LinearJet z J (s*t) (s*d) g (fun n => s*w n) (fun n => s*k n) := by
  refine ⟨hl.root,hl.last,fun n hn => ?_,fun n hn => ?_⟩
  · rw [mul_left_comm,hl.first n hn]
    interval_cases n <;> simp only [wLaw] <;> ring
  rw [mul_left_comm,hl.ratio n hn]
  interval_cases n <;> simp only [uLaw] <;> ring

theorem AtRoot.smul (hl : AtRoot A S a z J t d g) (s : K) :
    AtRoot A (C s*S) a z J (s*t) (s*d) (fun n => s*g n) := by
  have hm : turnAt A (C s*S) a = C s*turnAt A S a := by
    simpa using turnAt_const A S a 1 s
  have hp : swing (headAt A a) (C s*turnAt A S a) =
      C s*swing (headAt A a) (turnAt A S a) := by
    simpa using swing_const (headAt A a) (turnAt A S a) 1 s
  unfold AtRoot
  rw [hm,hp,show ∀ p : K[X], (C s*p).coeff = fun n => s*p.coeff n by
    intro p; funext i; rw [coeff_C_mul]]
  exact LinearJet.smul hl s

theorem Joined.smul (hl : Joined A S h η z₀ z₁ j₀ j₁ d t g k M) (s : K) :
    Joined A (C s*S) h η z₀ z₁ j₀ j₁ (s*d) (s*t) (fun n => s*g n) (fun n => s*k n) M := by
  refine ⟨(natDegree_C_mul_le _ _).trans hl.degree,hl.left.smul s,?_,hl.scale,fun i hi => ?_⟩
  · rw [mul_left_comm (C η),mul_left_comm (h⁻¹^2*η^4)]
    exact hl.right.smul s
  rw [show (∑ j ∈ Finset.range (i+1), (i.choose j:K)*(s*k (4-j))) =
      s*(∑ j ∈ Finset.range (i+1), (i.choose j:K)*k (4-j)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  linear_combination s*hl.moment i hi

theorem joint_scale [IsAlgClosed K] (O : ValuationSubring K) (S : K[X]) (d : K) :
    ∃ s t₀ d₀ S₀, Red O s t₀ ∧ Red O (s*d) d₀ ∧ RedPoly O (C s*S) S₀ ∧
      (t₀ ≠ 0 ∨ d₀ ≠ 0 ∨ S₀ ≠ 0) := by
  obtain ⟨s,v,q,_,hv,hq,hn⟩ := projective O (u := fun i : Bool => if i then d else 1)
    ⟨false,one_ne_zero⟩ S
  refine ⟨s,_,_,_,⟨v false,by simpa using hv false,rfl⟩,
    ⟨v true,by simpa [mul_comm] using hv true,rfl⟩,⟨q,hq,rfl⟩,?_⟩
  rcases hn with ⟨i,hi⟩|hc
  · cases i
    · exact Or.inl hi
    exact Or.inr (Or.inl hi)
  exact Or.inr (Or.inr hc)

end J2.Fourteen392
