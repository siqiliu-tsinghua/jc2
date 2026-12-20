module

public import J2.Octuple363.Patch
public import J2.Octuple363.Cuts
import J2.Moment.Prepare
public import J2.Moment.Residue

/-! # Linear combinations of the four rational tests -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}

/-- The four numerators after the common denominator P^12 is chosen. -/
inductive Numerator (P Q : Plane K) : Plane K → Prop
  | term (c : K) (l n : ℕ) (hl : l+3*n = 12) :
      Numerator P Q (MvPolynomial.C c*(x K^l * P^l * Q^(2*n)))
  | add {A B : Plane K} : Numerator P Q A → Numerator P Q B → Numerator P Q (A+B)

/-- Multiplication by y^8 clears all poles modulo x^15. -/
def Test (P Q W : Plane K) : Prop :=
  ∃ G, Numerator P Q G ∧ x K^15 ∣ y K^8*G - P^12*W

theorem Test.add (h : Test P Q R) (g : Test P Q S) : Test P Q (R+S) := by
  obtain ⟨A,ha,ea⟩ := h
  obtain ⟨B,hb,eb⟩ := g
  refine ⟨A+B,ha.add hb,?_⟩
  rw [mul_add,mul_add,add_sub_add_comm]
  exact dvd_add ea eb

theorem Board.reverse (h : Board P Q b J) (u : FullBounds P Q) :
    Moment.Order (invert 4 63 P) (invert 4 99 Q) 231 363 2 := by
  obtain ⟨S,hs⟩ := table u.unit (by decide) (by decide : 0 < 4) u.lp (n := 99) u.lq
  obtain ⟨a,ha⟩ := hs.source h.source (by decide) (E' := 231) (F' := 363) rfl rfl
  unfold Moment.Order
  rw [ha]
  exact dvd_mul_left _ _

theorem Numerator.full (w : Numerator P Q G) (h : Board P Q b J) (u : FullBounds P Q) :
    Bound (dir 1 4) G 3168 ∧ Fill (invert 4 63 P) 231 2904 2 (invert 4 792 G) := by
  induction w with
  | add _ _ s t =>
    exact ⟨s.1.add t.1,by unfold invert; rw [map_add]; exact s.2.add t.2⟩
  | term c l n hl =>
    have hx : Bound (dir 1 4) (x K) 12 := (bound_x K _).mono (by decide)
    let A := x K^l * P^l * Q^(2*n)
    have hN : (↑l:ℤ)*12+l*252+↑(2*n:ℕ)*396 = 3168 := by push_cast; omega
    have hA : Bound (dir 1 4) A 3168 := by
      rw [← hN]
      exact ((hx.pow l).mul (u.lp.pow l)).mul (u.lq.pow _)
    refine ⟨hA.C_mul c,?_⟩
    · have he : reindex (dir 1 4) 12 1 (x K) = x K^11 := by
        rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
        simp [wt_pair,monomial_pair]
      change Fill _ _ _ _ (reindex (dir 1 4) 3168 1 _)
      rw [reindex_C_mul,← hN,((hx.pow l).mul (u.lp.pow l)).reindex_mul (u.lq.pow _),
        (hx.pow l).reindex_mul (u.lp.pow l),hx.reindex_pow,u.lp.reindex_pow,u.lq.reindex_pow,
        he,← pow_mul,mul_comm (MvPolynomial.C c)]
      exact .term _ (11*l) l (2*n) _ (h.reverse u) (by omega)

theorem Numerator.side (w : Numerator P Q G) (hp : RationalMinors.Profile R U 63 168 3 21)
    (hq : Bound (dir (-1) 3) S 33)
    (hP : P = center b U) (hQ : Q = center b (reindex (dir (-1) 3) 33 1 S)) :
    ∃ T, RationalMinors.Mix R S T ∧ Bound (dir (-1) 3) T 264 ∧
      G = center b (reindex (dir (-1) 3) 264 1 T) := by
  induction w with
  | add _ _ s t =>
    obtain ⟨A,ha,ua,rfl⟩ := s
    obtain ⟨B,hb,ub,rfl⟩ := t
    exact ⟨A+B,ha.add hb,ua.add ub,by rw [map_add,map_add]⟩
  | term c l n hl =>
    have h : Bound (dir (-1) 3) R 21 := hp.side
    have hw := ((h.pow l).mul (hq.pow (2*n))).C_mul c
    have he : (l:ℤ)*21+↑(2*n:ℕ)*33 ≤ 264 := by omega
    refine ⟨_,.term c l (2*n),hw.mono he,?_⟩
    rw [hw.reindex_raise he,show (264-((l:ℤ)*21+↑(2*n:ℕ)*33)).toNat = l by omega,
      reindex_C_mul,(h.pow l).reindex_mul (hq.pow _),h.reindex_pow,hq.reindex_pow,
      hP,hQ,hp.coord]
    simp only [center,map_mul,map_pow,subst_C,subst_x]
    rw [mul_left_comm (x K^l),← mul_assoc (x K^l)]
    rfl

theorem Board.test (_h : Board P Q b J) (w : Patch P Q R b n (3*n+3)) (c : K)
    (hl : l+3*n = 12) : Test P Q (MvPolynomial.C c*(x K^l*R)) := by
  let A := x K^l * P^l * Q^(2*n)
  refine ⟨MvPolynomial.C c*A,.term _ _ _ hl,?_⟩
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

theorem read_full [CharZero K] [IsAlgClosed K]
    (w : Numerator P Q G) (h : Board P Q b J) (u : FullBounds P Q)
    (hd : x K^15 ∣ y K^8*G - P^12*R) :
    ∃ M, Cuts M ∧ ∀ j ≤ 4, ∀ i < 15, (M j).coeff i = entry R i (7-j) := by
  obtain ⟨hG,t⟩ := w.full h u
  have hu : MonicY (P^12) 756 := u.unit.pow 12
  have hp : Bound (dir 1 4) (P^12) 3024 := u.lp.pow 12
  obtain ⟨B,hB⟩ := table hu (by decide) (by decide : 0 < 4) hp (n := 792) hG
  have hm (j : ℕ) : ∃ S, Table (P^12) (y K^j*G) S 756 (j+792) 4 := by
    apply table hu (by decide) (by decide) hp
    rw [Nat.cast_add,add_mul]
    exact ((bound_y K _).pow j).mul hG
  choose T hT using hm
  have hs : Packet (invert 4 756 (P^12)) (invert 4 792 G) 2772 2904 2 := by
    refine ⟨invert 4 63 P,12,231,by decide,?_,rfl,t⟩
    exact u.lp.reindex_pow 1 12
  refine ⟨_,(cap hB hT hs).cuts,?_⟩
  intro j hj i hi
  have he : x K^15 ∣ y K^(7-j+1)*(y K^j*G)-(P^12)*R := by
    rwa [← mul_assoc,← pow_add,show 7-j+1+j=8 by omega]
  obtain ⟨L,_,hl⟩ := (hT j).div
  rw [Minors.forward,slice_coeff]
  exact (Moment.compare hu (by decide) (clear hu he) he (hT j).low hl hi).symm

theorem compare_piece {B : Plane K} {N : ℕ} (t : Piece P Q B R m N) (hb : border B = border P)
    (hm : 0 < m) (hl : l ≤ N) (hd : x K^l ∣ y K^(k+1)*Q-P*U) (hi : i < l) :
    entry R i (m-1) = entry U i k := by
  obtain ⟨A,W,V,h⟩ := Moment.preparation (hb ▸ t.monic.border_monic : (border P).Monic)
    (hb ▸ t.monic.border_degree) hm (by omega : 0 < N)
  refine (h.compare hm hl ?_ hd hi ⟨_,_,t,rfl⟩).symm
  apply clear h.monic (U := U)
  obtain ⟨L,hL⟩ := h.repr
  obtain ⟨D,hD⟩ := h.unit
  obtain ⟨Z,hZ⟩ := hd
  refine ⟨W*Z+x K^(N-l)*(W*L*U-D*A*U),?_⟩
  rw [mul_add,← mul_assoc (x K^l) (x K^(N-l)),← pow_add,Nat.add_sub_of_le hl]
  linear_combination W*hZ + W*U*hL - A*U*hD

theorem read_side [CharZero K] [IsAlgClosed K]
    (w : Numerator P Q G) (s : SideBounds P Q b)
    (hd : x K^15 ∣ y K^8*G - P^12*R) :
    ∃ M, Cuts M ∧ ∀ j ≤ 4, ∀ i < 15, (M j).coeff i = entry R i (7-j) := by
  obtain ⟨A,S,U,hp,hj,hq,hP,hQ⟩ := s
  obtain ⟨T,ht,hw,hG⟩ := w.side hp hq hP hQ
  have hs : RationalMinors.Mixed (A^12) T := ⟨A,S,12,hj,by decide,rfl,ht⟩
  obtain ⟨B,M,hM,hb,hc⟩ := (hp.pow (by decide : 0 < 12)).mixture hs
    (V := reindex (dir (-1) 3) 264 1 T) (j := 264) hw rfl (e := 12) rfl (by decide : 0 < 140) 3 b
  rw [map_pow,← hP,← hG] at hM
  rw [map_pow,← hP] at hb
  refine ⟨M,Cuts.of_profile hc,?_⟩
  intro j hj i hi
  obtain ⟨Z,hZ,hf⟩ := hM j (by omega)
  rw [← hf,slice_coeff]
  exact compare_piece hZ hb (by decide) (by decide : 15 ≤ 140)
    (by rwa [← mul_assoc,← pow_add,show 7-j+1+j=8 by omega]) hi

theorem Test.read [CharZero K] [IsAlgClosed K]
    (w : Test P Q R) (h : Board P Q b J) :
    ∃ M, Cuts M ∧ ∀ j ≤ 4, ∀ i < 15, (M j).coeff i = entry R i (7-j) := by
  obtain ⟨G,t,hd⟩ := w
  rcases h.bounds with u|s
  · exact read_full t h u hd
  exact read_side t s hd

end J2.Octuple363
