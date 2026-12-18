module

public import J2.Octuple363.Patch
public import J2.Octuple363.Early
public import J2.Moment.Residue

/-! # Linear combinations of the four rational tests -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}

/-- A combination of the four quotients with denominator P^12.
Multiplication by y^8 clears all its poles modulo x^15. -/
def Test (P W : Plane K) : Prop :=
  ∃ G, Bound (dir 1 4) G 3168 ∧ Fill (invert 4 63 P) 231 2904 2 (invert 4 792 G) ∧
    x K^15 ∣ y K^8*G - P^12*W

theorem Test.add (h : Test P R) (g : Test P S) : Test P (R+S) := by
  obtain ⟨A,ha,fa,ea⟩ := h
  obtain ⟨B,hb,fb,eb⟩ := g
  refine ⟨A+B,ha.add hb,by unfold invert; rw [map_add]; exact fa.add fb,?_⟩
  rw [mul_add,mul_add,add_sub_add_comm]
  exact dvd_add ea eb

theorem Board.reverse (h : Board P Q b J) :
    Moment.Order (invert 4 63 P) (invert 4 99 Q) 231 363 2 := by
  obtain ⟨S,hs⟩ := table h.unit (by decide) (by decide : 0 < 4) h.lp (n := 99) h.lq
  obtain ⟨a,ha⟩ := hs.source h.source (by decide) (E' := 231) (F' := 363) rfl rfl
  unfold Moment.Order
  rw [ha]
  exact dvd_mul_left _ _

theorem Board.test (h : Board P Q b J) (w : Patch P Q R b n (3*n+3)) (c : K)
    (hl : l+3*n = 12) : Test P (MvPolynomial.C c*(x K^l*R)) := by
  have hx : Bound (dir 1 4) (x K) 12 := (bound_x K _).mono (by decide)
  let A := x K^l * P^l * Q^(2*n)
  have hN : (↑l:ℤ)*12+l*252+↑(2*n:ℕ)*396 = 3168 := by push_cast; omega
  have hA : Bound (dir 1 4) A 3168 := by
    rw [← hN]
    exact ((hx.pow l).mul (h.lp.pow l)).mul (h.lq.pow _)
  refine ⟨MvPolynomial.C c*A,hA.C_mul c,?_,?_⟩
  · have he : reindex (dir 1 4) 12 1 (x K) = x K^11 := by
      rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
      simp [wt_pair,monomial_pair]
    change Fill _ _ _ _ (reindex (dir 1 4) 3168 1 _)
    dsimp only [A]
    rw [reindex_C_mul,← hN,((hx.pow l).mul (h.lp.pow l)).reindex_mul (h.lq.pow _),
      (hx.pow l).reindex_mul (h.lp.pow l),hx.reindex_pow,h.lp.reindex_pow,h.lq.reindex_pow,
      he,← pow_mul,mul_comm (MvPolynomial.C c)]
    exact .term _ (11*l) l (2*n) _ h.reverse (by omega)
  obtain ⟨Z,hZ⟩ := w.close
  refine ⟨MvPolynomial.C c*(P^l*Z),?_⟩
  dsimp only [A]
  rw [show P^12 = P^l*P^(3*n) by rw [← pow_add,hl],
    show x K^15 = x K^l*x K^(3*n+3) by rw [← pow_add,show l+(3*n+3) = 15 by omega]]
  linear_combination MvPolynomial.C c*x K^l*P^l*hZ

private theorem clear (hp : MonicY P m) (hd : x K^i ∣ Q-P*U) :
    Moment.Quiet P Q m i := by
  intro L T hr j hj
  have hu : x K^i ∣ (L*Q-P*T)*1+(T-L*U)*P := by
    convert dvd_mul_of_dvd_right hd L using 1
    ring
  exact x_dvd_entry (low_cancel hr hp (by rw [map_one]; exact ⟨0,1,by simp⟩) hu) hj _

theorem Test.read [CharZero K] [IsAlgClosed K]
    (w : Test P R) (h : Board P Q b J) :
    ∃ M, Cap M ∧ ∀ j ≤ 4, ∀ i < 15, (M j).coeff i = entry R i (7-j) := by
  obtain ⟨G,hG,t,hd⟩ := w
  have hu : MonicY (P^12) 756 := h.unit.pow 12
  have hp : Bound (dir 1 4) (P^12) 3024 := h.lp.pow 12
  obtain ⟨B,hB⟩ := table hu (by decide) (by decide : 0 < 4) hp (n := 792) hG
  have hm (j : ℕ) : ∃ S, Table (P^12) (y K^j*G) S 756 (j+792) 4 := by
    apply table hu (by decide) (by decide) hp
    rw [Nat.cast_add,add_mul]
    exact ((bound_y K _).pow j).mul hG
  choose T hT using hm
  have hs : Packet (invert 4 756 (P^12)) (invert 4 792 G) 2772 2904 2 := by
    refine ⟨invert 4 63 P,12,231,by decide,?_,rfl,t⟩
    exact h.lp.reindex_pow 1 12
  refine ⟨_,cap hB hT hs,?_⟩
  intro j hj i hi
  have he : x K^15 ∣ y K^(7-j+1)*(y K^j*G)-(P^12)*R := by
    rwa [← mul_assoc,← pow_add,show 7-j+1+j=8 by omega]
  obtain ⟨L,_,hl⟩ := (hT j).div
  rw [Minors.forward,slice_coeff]
  exact (Moment.compare hu (by decide) (clear hu he) he (hT j).low hl hi).symm

end J2.Octuple363
