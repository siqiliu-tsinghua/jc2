module

public import J2.Horiz360.Stationary
public import J2.Horiz360.Six

/-! # The fourteenfold terminal with two horizontal companions -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors CommonRow

omit [CharZero K] [IsAlgClosed K] in
theorem Delay.move {L : ℕ → K[X]} (ht : Delay M)
    (t : Minors.Table P Q B 40 256 1 M)
    (u : Minors.Table (center z P) (center z Q) (center z B) 40 256 1 L) : Delay L := by
  intro hd
  have he (i : ℕ) (hi : i ≤ 22) := centered_zero t u (by decide) (h := 1) (by decide)
    (i := i) (by omega)
  exact (he _ le_rfl).mp (ht (X_pow_dvd_iff.mpr (fun j hj =>
    (he _ hj.le).mpr (X_pow_dvd_iff.mp hd _ hj))))

theorem at_fourteen (h : Horizontal P Q T 2 3 100 20)
    (hc : Centered P Q 2 3 100 20 90) (ht : (row T).rootMultiplicity t = 5)
    (hp : Bound (dir (-1) 5) P 20) (hq : Bound (dir (-1) 5) Q 30)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : Face 2 3 10 4 20 (reindex (dir (-1) 5) 20 1 (MvPolynomial.C a*P))
      (reindex (dir (-1) 5) 30 1 (MvPolynomial.C b*Q)) f J)
    (hs : Fourteen23.SourceRow (reindex (dir (-1) 5) 20 1 (MvPolynomial.C a*P))
      (reindex (dir (-1) 5) 30 1 (MvPolynomial.C b*Q)))
    (hz : f.rootMultiplicity z = 14) (ho : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 2) :
    False := by
  have hj : Keller (MvPolynomial.C a*P) (MvPolynomial.C b*Q) := by
    obtain ⟨v,hv,hj⟩ := h.minimal.keller
    exact ⟨a*(b*v),mul_ne_zero ha (mul_ne_zero hb hv),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  let U := reindex (dir (-1) 5) 20 1 (MvPolynomial.C a*P)
  let V := reindex (dir (-1) 5) 30 1 (MvPolynomial.C b*Q)
  have hP : Profile (MvPolynomial.C a*P) U 40 180 5 20 := by
    obtain ⟨hn,hd,hm⟩ := h.top_orders
    refine ⟨by decide,by decide,(h.minimal.horizontal h.left).bound.C_mul a,hp.C_mul a,rfl,?_,?_,?_,
      (total_bound h.data.left).C_mul a,?_,?_⟩
    · rw [slice_border,hf.first,← show (f^2).natDegree = 40 by rw [natDegree_pow,hf.degree],
        coeff_natDegree]
      exact (hf.monic.pow _).leadingCoeff
    · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn
    · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn,natDegree_C,zero_add,hd]
    · intro w hw
      rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
        rootMultiplicity_C,zero_add,hm]
      have hh := Cover.two_orders h.ne hw
      rw [h.degree,h.order_zero hc] at hh
      omega
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,hm,h.order_zero hc]
  have hy : Bound (axis 1) U 40 := reindex_y _ hP.height
  obtain ⟨B,M,tab,hborder⟩ := local_table hy hP.pos hP.unit V (by decide : 0 < 256) 1
  have hu := strict h ht ha hj rfl hP (hq.C_mul b) tab hborder
  have htab := tab.centered hP.pos z
  have hm (w : K) : (f.comp (X+C z)).rootMultiplicity w = f.rootMultiplicity (w+z) := by
    rw [order_comp hf.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  exact Frame.contradiction ⟨⟨hf.translate z,by rw [hm,zero_add,hz],fun w hw => by
    rw [hm]; exact ho _ (by simpa),hs.change _⟩,htab,hu.move tab htab⟩

theorem track114 (g : Routed P Q H z 2 3 100 20 90 20 5 1 10 4 14 ⟨90,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc : Centered P Q 2 3 100 20 90 := g.centered
  obtain ⟨w,hw⟩ := fifth_site h hc
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨hz,ho⟩ := g.toBranch.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨i,hi⟩ := index hf (z := z^5) (by rw [hz]; decide) (by rw [hz]; decide)
  have hd := hi.horizontal_dvd h hc g.leading_left.bound g.leading_right.bound
    ha hb (by decide) rfl hf.degree (by decide) w
  rw [hw] at hd
  have he : i = 46 := by
    refine hi.bound.eq_or_lt.resolve_right fun hi' => hi.primitive hi' ?_
    have := hi.dvd hi' (z^5)
    rw [hz] at this
    omega
  subst i
  obtain ⟨F,L,e,u,_⟩ := hi.witness
  obtain ⟨G,hG,_⟩ := u.eq
  have hp := g.leading_left.bound
  have hq := g.leading_right.bound
  have hv : J2.mixed (↑(5:ℕ)) 1 = dir (-1) 5 := by funext j; fin_cases j <;> simp
  rw [Nat.cast_one,hv] at hp hq hf hG
  rw [← reindex_C_mul,← reindex_C_mul] at hf hG
  exact at_fourteen h hc hw hp hq ha hb hf ⟨F,e,G,hG⟩ hz ho

end J2.Horiz360
