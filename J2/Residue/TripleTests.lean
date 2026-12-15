module

public import J2.Residue.TripleProbe
public import J2.Residue.SplitWeight

/-! # All test weights up to the strict one-third bound -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {E F m n h q j N : ℕ}

def fourthWeight (a : K) : Plane K := y K^2*(y K^2-MvPolynomial.C a*x K)

theorem fourth_level (a : K) (b : ℕ) (hb : b ≤ 2) : Level (dir b 1) (fourthWeight a) 4 := by
  have hy : Bound (dir b 1) (y K^2) 2 := by simpa using (bound_y K (dir b 1)).pow 2
  exact hy.mul (hy.sub (((bound_x K _).C_mul a).mono (by rw [dir_zero]; omega)))

open MvPolynomial in
theorem fourth_face (a : K) : faceCol (dir 2 1) 4 (fourthWeight a) =
    Polynomial.X^2*(Polynomial.X^2-Polynomial.C a) := by
  have hy : IsWeightedHomogeneous (dir 2 1) (y K^2) 2 := (isWeightedHomogeneous_X K _ 1).pow 2
  have hx : IsWeightedHomogeneous (dir 2 1) (x K) 2 := isWeightedHomogeneous_X K _ 0
  have hh : IsWeightedHomogeneous (dir 2 1) (fourthWeight a) 4 := hy.mul (hy.sub (hx.C_mul a))
  rw [faceCol,hh.weightedHomogeneousComponent_same]
  simp [fourthWeight]

theorem Test.plain {i : ℕ} (h : AtIndex P (y K^j*Q) m N i 0) : Test P Q m N i j :=
  ⟨y K^j,0,by simp,fun _ => rfl,h⟩

theorem power_face (K : Type*) [Field K] (j : ℕ) :
    faceCol (dir 1 1) j (y K^j) = (X:Polynomial K)^j := by
  have hh := (MvPolynomial.isWeightedHomogeneous_X K (dir 1 1) 1).pow j
  rw [nsmul_eq_mul,dir_one,mul_one] at hh
  rw [faceCol,hh.weightedHomogeneousComponent_same]
  simp

variable [CharZero K] [IsAlgClosed K]

theorem triple_tests {c₀ : ℤ} (hc₀ : 1 ≤ c₀) (t : Table P Q R m n 1) (s : Source P Q E F c₀)
    (hc : c₀ ≤ (E:ℤ)+F) (he : 0 < E) (hm : m = 3*E) (hn : n = 3*F)
    (hq : E+q = F) (h₁ : 0 < q) (hs : Poles.TripleFourSide P m E)
    (h₂ : h ≤ 2) (hj : j+1 < 3*h) (N : ℕ) :
    Test P Q m N (q+h) j := by
  have hy (b : ℕ) : Level (dir b 1) (y K^j) j := (bound_y K _).pow j
  rcases hs with h₃|⟨h₂',a,ha⟩|⟨b,hb,h₀,hb',hp,hp'⟩
  · exact Test.plain (probe hc₀ t s hc he hm hn hq h₁ h₂ (b := 3) (by decide) le_rfl h₃
      (hy 1) (hy 3) (.inl hj) N)
  · by_cases hl : j+1 ≤ 2*h
    · exact Test.plain (probe hc₀ t s hc he hm hn hq h₁ h₂ (b := 2) (by decide) (by decide)
        h₂' (hy 1) (hy 2) (.inr ⟨by decide,.inl hl⟩) N)
    have : h = 2 := by omega
    have : j = 4 := by omega
    subst j h
    refine ⟨fourthWeight a,0,by simp [fourthWeight]; ring,fun _ => rfl,
      probe hc₀ t s hc he hm hn hq h₁ le_rfl (b := 2) (by decide) (by decide)
        h₂' (fourth_level a 1 (by decide)) (fourth_level a 2 le_rfl)
        (.inr ⟨by decide,.inr ⟨rfl,?_⟩⟩) N⟩
    intro z
    simp only [show (3-2)*E = E by omega,Nat.cast_ofNat,fourth_face]
    refine ⟨(ha z).1,fun hx => ?_⟩
    rcases (ha z).2 hx with hz|hz <;> simp [hz]
  have h₀' : Level (dir (↑(1:ℕ)) 1) P m := t.first
  by_cases hl : j ≤ h
  · apply Test.plain
    apply probe hc₀ t s hc he hm hn hq h₁ h₂ (b := 1) le_rfl (by decide) h₀' (hy 1) (hy 1) _ N
    refine .inr ⟨by decide,?_⟩
    rcases hl.eq_or_lt with rfl|hl'
    · refine .inr ⟨by omega,fun z => ?_⟩
      rw [Nat.cast_one,show 3-1 = 2 by rfl,power_face]
      by_cases hz : z = 0
      · rw [hz,h₀]
        exact ⟨le_rfl,fun _ => by rw [eval_pow,eval_X,zero_pow (by omega)]⟩
      have hv : idx 0 m ∈ P.support := MvPolynomial.mem_support_iff.mpr
        (by rw [← border_coeff,t.monic.border_top]; exact one_ne_zero)
      have hd : (faceCol (dir 1 1) m P).natDegree = m := by
        simpa using h₀'.faceCol_degree hv (by decide) (by decide)
      have hu := Cover.two_orders (show faceCol (dir 1 1) m P ≠ 0 by
        intro e; rw [e,natDegree_zero] at hd; omega) hz
      omega
    exact .inl (by omega)
  have hh : h = 2 := by omega
  subst h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨c,hc'⟩ := split_test hc₀ t s hc he hm hn hq (j := l) (by omega) (by omega)
    hb h₀ hb' hp hp' N
  exact ⟨_,c,by simp [splitWeight,pow_succ]; ring,by omega,hc'⟩

end J2.Residue
