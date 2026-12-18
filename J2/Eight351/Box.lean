module

public import J2.Eight351.BoxSplit
public import J2.Eight351.BoxNormalize
public import J2.Eightfold.Full
public import J2.OneFifty.Endgame
public import J2.Octuple.Signal

/-! # The bounded three-site case at degree thirty -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

open Octuple Eightfold Eightfold.Mother

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f F S L : K[X]} {J z w u : K}

theorem residual (h : Clock 2 3 (F^8*L) S 1) (hf : F ≠ 0) (df : F.natDegree = 3)
    (hl : L ≠ 0) (dl : L.natDegree = 6)
    (ho : ∀ x : K, (F^8*L).rootMultiplicity x ≤ 8) (hs : ∀ x : K, L.rootMultiplicity x ≤ 1) :
    ∃ R, R.natDegree = 11 ∧ clockOp F L R = 1 := by
  have hm := mul_ne_zero hf hl
  have hdiv : F*L ∣ S := by
    apply GD.dvd_of_orders hm
    intro x
    have hz := ho x
    have h₀ := hs x
    rw [rootMultiplicity_mul h.nz,order_pow hf] at hz
    rw [rootMultiplicity_mul hm]
    by_cases hp : 0 < F.rootMultiplicity x+L.rootMultiplicity x
    · have hr : (F^8*L).IsRoot x := by
        rw [← rootMultiplicity_pos h.nz,rootMultiplicity_mul h.nz,order_pow hf]
        omega
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hr).1
      omega
    omega
  obtain ⟨R,hr⟩ := hdiv
  have hn := h.nonzero
  rw [hr] at hn
  have dg : S.natDegree = 3+6+R.natDegree := by
    rw [hr,natDegree_mul hm (right_ne_zero_of_mul hn),natDegree_mul hf hl,df,dl]
  have hh : (F^8*L).natDegree = 30 := by
    rw [natDegree_mul (pow_ne_zero 8 hf) hl,natDegree_pow,df,dl]
  have dd := h.degree (by omega) (by omega)
  refine ⟨R,by omega,?_⟩
  have he := h.eqn
  rw [hr,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [clockOp]
  linear_combination he

theorem exclude_box (g : Face 2 3 3 2 30 P Q f J) (s : Trio f z w u)
    (hu : Bound (axis 0) P 6) (hv : Bound (axis 0) Q 9) : False := by
  have hm : Many 30 (center z P) (center z Q) (f.comp (X+C z)) J := by
    refine ⟨g.translate z,?_,?_⟩
    · rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add]
      exact s.high z (by simp)
    intro t
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    by_cases ht : t+z ∈ [z,w,u]
    · exact .inr (s.high _ ht)
    exact .inl (s.low _ ht)
  obtain ⟨H,M,hs⟩ := hm.square (center_bound hu z) (center_bound hv z)
  have hd := hs.degree
  rw [hm.degree] at hd
  have hh (a : K) (ha : a ∈ [z,w,u]) : 0 < H.rootMultiplicity (a-z) := by
    have he := hs.order (a-z)
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,sub_add_cancel,
      s.high a ha] at he
    have := hs.orders (a-z)
    omega
  have hne := s.distinct
  simp at hne
  have h₁ := hh z (by simp)
  have h₂ := hh w (by simp)
  have h₃ := hh u (by simp)
  have := three_orders hs.heavy
    (show z-z ≠ w-z by simpa [eq_comm,sub_eq_zero] using hne.2.1.1)
    (show z-z ≠ u-z by simpa [eq_comm,sub_eq_zero] using hne.2.1.2)
    (show w-z ≠ u-z by simpa using hne.2.2)
  have hH : H.natDegree = 3 := by omega
  have hM : M.natDegree = 6 := by omega
  obtain ⟨S,hS⟩ := hm.clock
  rw [hs.mother] at hS
  have ho (x : K) : (H^8*M).rootMultiplicity x ≤ 8 := by
    rw [← hs.mother]
    have := hm.orders x
    omega
  obtain ⟨R,hr,he⟩ := residual hS hs.heavy hH hs.light hM ho hs.orders
  obtain ⟨c,d,hc,hf⟩ := Box.split hs hH hM
  rw [hf] at he
  exact Box.no_clock hs.heavy hH hr hc he

end J2.Eight351
