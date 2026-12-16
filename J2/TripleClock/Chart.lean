module

public import J2.TripleClock.Conic

/-! # Reconstructing the light cubic from the two ratios -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
variable {r s t v A : K}

def correction (v w p q c : K) : K[X] :=
  C (p+q-c)*X^2 + C (-p*w-q*v+c*(v+w))*X - C (c*v*w)

theorem interpolate {p' q' : K} (hl : L.Monic) (dl : L.natDegree = 3)
    (hv : v ≠ 0) (hw : w ≠ 0) (hd : v-w ≠ 0)
    (h₁ : L.eval v = A*p'*v*(v-w)) (h₂ : L.eval w = A*q'*w*(w-v))
    (h₀ : L.eval 0 = -A*c*v*w) :
    L = cubic v w + C A*correction v w p' q' c := by
  rw [add_comm,← sub_eq_iff_eq_add]
  classical
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ {v,w,0}
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [cubic,correction,h₁,h₂,h₀] <;> ring
  have hn := sub_ne_zero.mp hd
  rw [Finset.card_insert_of_notMem (by simp [hn,hv]),
    Finset.card_insert_of_notMem (by simp [hw]),Finset.card_singleton]
  apply max_lt
  · have he : (L-cubic v w).natDegree ≤ 2 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff_sub]
      rcases eq_or_lt_of_le (show 3 ≤ i by omega) with h|h
      · subst i
        rw [show L.coeff 3 = 1 by rw [← dl,hl.coeff_natDegree],
          show (cubic v w).coeff 3 = 1 by rw [← cubic_degree v w,(cubic_monic v w).coeff_natDegree],
          sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (dl.trans_lt h),
        coeff_eq_zero_of_natDegree_lt ((cubic_degree v w).trans_lt h),sub_self]
    omega
  have he : (C A*correction v w p' q' c).natDegree ≤ 2 := by
    unfold correction
    compute_degree!
  omega

theorem light (hl : L.Monic) (dl : L.natDegree = 3)
    (hb : b ≠ 0) (hu : u ≠ 0) (hd : b^2- -u^2 ≠ 0) (hr : r*b = u)
    (hw : L.eval (-u^2) ≠ 0)
    (h₁ : L.eval (b^2) = r^3*L.eval (-u^2))
    (h₀ : L.eval 0 = s*(1+r^2)*L.eval (-u^2)) :
    ∃ A : K, A ≠ 0 ∧ L = cubic (b^2) (-u^2) +
      C A*correction (b^2) (-u^2) (u^5) (b^5) (s*b*(b^2- -u^2)^2) := by
  let D := b^5*u^2*(b^2- -u^2)
  have hn : D ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hu)) hd
  let A := L.eval (-u^2)/D
  have he : L.eval (-u^2) = A*(b^5*u^2*(b^2- -u^2)) := (div_mul_cancel₀ _ hn).symm
  refine ⟨A,div_ne_zero hw hn,interpolate hl dl (pow_ne_zero _ hb)
    (neg_ne_zero.mpr (pow_ne_zero _ hu)) hd ?_ ?_ ?_⟩
  · rw [h₁,he,← hr]
    ring
  · rw [he]
    ring
  rw [h₀,he,← hr]
  ring

def leftRoot (t e : K) : K := (t^2+e)^2
def rightRoot (t e : K) : K := -(11*(t^2-e))^2

def roots (t e : K) := cubic (leftRoot t e) (rightRoot t e)

def lights (t e A : K) := roots t e +
  C A*correction (leftRoot t e) (rightRoot t e) ((11*(t^2-e))^5)
    ((t^2+e)^5) (2*e*t*(leftRoot t e-rightRoot t e)^2)

structure Chart (t e A : K) (R : K[X]) : Prop where
  an : A ≠ 0
  nz : t*(t^4-e^2) ≠ 0
  rm : R.Monic
  rd : R.natDegree = 12
  ld : (lights t e A).natDegree = 3
  clock : ∃ a, clockOp (roots t e) (lights t e A) R = C a

theorem Model.chart [CharP K 61] [IsAlgClosed K]
    (h : Model z w k l L R V) (hn : NontrivialModel z w L R V) :
    ∃ t e A : K, ∃ R : K[X], branch e ∧ Chart t e A R := by
  obtain ⟨d,hd,he⟩ := h.survives hn
  have ho := regular hd he
  obtain ⟨r,s,hr⟩ := h.angles.ratios ho
  let e := -k/l
  obtain ⟨t,hu,hb,hb₀,ht⟩ := parametrize hr.conic hr.unit hr.rn hr.sn
  let a := leftRoot t e/z
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero 2 hb₀) ho.zn
  have hv : z*a = leftRoot t e := mul_div_cancel₀ _ ho.zn
  have hw : w*a = rightRoot t e := by
    change w*a = -(11*(t^2- -k/l))^2
    rw [← hu,mul_pow,show (t^2+ -k/l)^2 = z*a from hv.symm]
    linear_combination a*hr.square
  have hc := h.scale_by ha
  have h₁ := scale_eval ha 3 L z
  have h₂ := scale_eval ha 3 L w
  have h₀ := scale_eval ha 3 L 0
  have hΔ : z*a-w*a ≠ 0 := by rw [← sub_mul]; exact mul_ne_zero ho.zw ha
  rw [hv,hw] at hc hΔ
  rw [hv,hr.pair] at h₁
  rw [hw] at h₂
  rw [zero_mul,hr.third] at h₀
  unfold leftRoot at h₁
  unfold rightRoot at h₂
  have hu₀ : 11*(t^2-e) ≠ 0 := hu.symm.trans_ne (mul_ne_zero hr.rn hb₀)
  obtain ⟨A,hA,hL⟩ := light (s := s) hc.lm hc.ld hb₀ hu₀ hΔ hu
    (h₂.trans_ne (mul_ne_zero (pow_ne_zero _ ha) ho.wz))
    (by rw [h₁,h₂]; ring)
    (by rw [h₀,h₂]; ring)
  rw [hb] at hL
  change scale 3 a L = lights t e A at hL
  rw [hL] at hc
  exact ⟨t,e,A,_,labels h.angles.first h.angles.other,hA,ht,hc.rm,hc.rd,hc.ld,hc.clock⟩

end J2.TripleClock
