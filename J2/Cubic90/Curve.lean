module

public import J2.Cubic90.Critical

/-! # A degree-five remainder is necessary on the axis -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open AxisFour
variable {K : Type*} [Field K] [CharZero K] {p q T r A B W : K[X]} {c : K}
    {P Q : Plane K} {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] in
theorem translate (hp : p.natDegree = 6) (hq : q.natDegree = 9)
    (hw : W.natDegree ≤ 4) (hd : p ∣ q-W) (a b u : K) :
    ∃ Z : K[X], Z.natDegree ≤ 4 ∧ p+C u ∣ q-C a*p-C b-Z := by
  obtain ⟨S,hS⟩ := hd
  have hh := natDegree_sub_le q W
  have hs : S.natDegree ≤ 3 := by
    by_cases hn : S = 0
    · simp [hn]
    rw [hS,natDegree_mul (ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)) hn] at hh
    omega
  exact ⟨W-C b-C u*(S-C a),by compute_degree; omega, S-C a,by linear_combination hS⟩

variable [IsAlgClosed K]

theorem necessary (hp : (border P).natDegree = 6) (hq : (border Q).natDegree = 9)
    (hr : Regular (border P) (border Q)) (h : CommonRow.Expansion 2 3 F)
    (hd : (border (F 0 P Q)).natDegree ≤ 3)
    (hw : W.natDegree ≤ 4) (hdiv : border P ∣ border Q-W) : False := by
  obtain ⟨a,b,d,e,c,he⟩ := form h P Q
  obtain ⟨A,B,U,V,T,ht⟩ := normal (border P) (border Q) a b d e c
  rw [← he] at ht
  have dp : (border P+C U).natDegree = 2*3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega),hp]
  have dq : (border Q-C A*border P-C B).natDegree = 3*3 := by
    have ht := natDegree_C_mul_le A (border P)
    have hd' := natDegree_sub_eq_left_of_natDegree_lt
      (show (C A*border P).natDegree < (border Q).natDegree by omega)
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega),hd',hq]
  obtain ⟨Z,hz,hz'⟩ := translate hp hq hw hdiv A B U
  obtain ⟨S,r,L,D,h₀⟩ := reduce (c := V) dp dq (by decide) (by
    rw [ht]; exact (natDegree_add_le ..).trans (by rw [natDegree_C]; omega))
  have hh : ∃ z, (derivative (border P+C U)).eval z = 0 ∧
      (derivative (border Q-C A*border P-C B)).eval z = 0 := by
    rcases h₀ with h₀|h₀
    · exact Cubic90.critical h₀ dp hz hz'
    simpa only [map_neg,eval_neg,neg_eq_zero] using Cubic90.critical h₀ dp (W := -Z) (by simpa using hz)
      (by rw [neg_sub_neg]; exact dvd_sub_comm.mp hz')
  obtain ⟨z,hl,hm⟩ := hh
  simp at hl
  exact hr z hl (by simpa [derivative_mul,hl] using hm)

end J2.Cubic90
