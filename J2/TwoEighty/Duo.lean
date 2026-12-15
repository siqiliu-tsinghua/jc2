module

public import J2.TwoEighty.Probe
public import J2.Residue.AllRoots
public import J2.Sixfold.Shift
public import J2.Sixfold.Split

/-! # Pairing the two triple branches without losing leading constants -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial Cover Residue Cluster Opposite

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}variable {g : K[X]} {l m w : K}

theorem pair_factor (hf : f.Monic) (hd : f.natDegree = 6) (hne : t ≠ b)
    (ht : f.rootMultiplicity t = 3) (hb : f.rootMultiplicity b = 3) :
    f = (X-C t)^3*(X-C b)^3 := by
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  have h := pow_rootMultiplicity_dvd f t
  have h' := pow_rootMultiplicity_dvd f b
  rw [ht] at h
  rw [hb] at h'
  have hm := (monic_X_sub_C t).pow 3
  have hn := (monic_X_sub_C b).pow 3
  exact eq_of_monic_of_dvd_of_natDegree_le (hm.mul hn) hf
    (hc.pow.mul_dvd h h') (by rw [hd,natDegree_mul hm.ne_zero hn.ne_zero]; simp)

theorem paired_border {F : K[X]} (hp : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) (center a P)
      (-((↑(1:ℕ):ℤ)*↑(r*6:ℕ)))) (hs : border P = f^r) (hf : f = (X-C a)^6*g)
    (hm : F.Monic) (hd : F.natDegree = 6)
    (hu : ∃ c : K, c ≠ 0 ∧ border (focus 1 1 (r*6) (center a P)) = C c*F^r) :
    border (focus 1 1 (r*6) (center a P)) = (C (g.eval a)*F)^r := by
  obtain ⟨c,_,he⟩ := hu
  have ht := hp.initial_top (by decide)
  change (border (focus 1 1 (r*6) (center a P))).coeff (r*6) = _ at ht
  have hh : (F^r).natDegree = r*6 := by rw [natDegree_pow,hd]
  rw [he,coeff_C_mul,centered_top hs hf,← hh,(hm.pow _).coeff_natDegree,mul_one] at ht
  rw [he,ht,mul_pow,map_pow]

structure Duo (P Q : Plane K) (f : K[X]) (a t b z J : K) : Prop where
  nz : z ≠ 0
  jac : J ≠ 0
  center_ne : a ≠ 0
  ne : t ≠ b
  monic : f.Monic
  degree : f.natDegree = 6
  order_t : f.rootMultiplicity t = 3
  order_b : f.rootMultiplicity b = 3
  hp : border P = (C z*f)^2
  hq : border Q = (C z*f)^5
  source : localJac 16 40 P Q = MvPolynomial.C J*x K^52
  first : Chart (center t P) (center t Q) 2 5 8 4 3
  second : Chart (center b P) (center b Q) 2 5 8 4 3
  moment : ∀ u v w j : K, AtIndex (P^2) (corrected a t u v b w j*Q) 24 140 13 0

theorem Duo.values (h : Duo P Q f a t b z J) (u v w j : K) :
    ∃ x y, Value (center t (P^2)) (center t (corrected a t u v b w j*Q)) 12 140 13 x ∧
      Value (center b (P^2)) (center b (corrected a b w j t u v*Q)) 12 140 13 y ∧ x+y = 0 := by
  have he : border (P^2) = C (z^4)*f^4 := by
    rw [map_pow,h.hp,← pow_mul,mul_pow,map_pow]
  obtain ⟨r,hr,hh⟩ := (h.moment u v w j).all_roots (r := 4) (m := 6) he
    (pow_ne_zero _ h.nz) h.monic h.degree (by decide) (by decide) (by decide)
    (xs := [t,b]) (by simp [h.ne]) (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> simp [h.order_t,h.order_b]) (by simp [h.order_t,h.order_b])
  refine ⟨r t,r b,by simpa [h.order_t] using hh t (by simp),?_,by simpa using hr⟩
  rw [swap]
  simpa [h.order_b] using hh b (by simp)

variable [CharZero K] [IsAlgClosed K]

theorem Frame.duo (h : Frame 2 2 6 P Q f J a c d) :
    ∃ U V F t b z L, Duo U V F a t b z L := by
  have ha := h.orbit a rfl
  have ch := h.data.chart ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U,V,i,j,d',e,path,h',T,u,he|⟨hlt,H,hH,hm⟩⟩ := ch.resolve
  · exact absurd (h'.gridEnd T u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 14 14 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) T u hlt hH hm
  have eq : live 2 5 14 5 14 0 1 6 = [⟨1,1,8,4,3,[3]⟩,⟨1,1,8,4,0,[3,3]⟩] := by
    decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hc
  obtain ⟨rfl,rfl,rfl,rfl,t,b,hne,ht,hb⟩ : i = 1 ∧ j = 1 ∧ d' = 8 ∧ e = 4 ∧
      ∃ t b, t ≠ b ∧ (col H).rootMultiplicity t = 3 ∧ (col H).rootMultiplicity b = 3 := by
    rcases hc with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,_,hl⟩
    · obtain ⟨z,hz,hz'⟩ := Cluster.realize (hH.col_ne T.bp) ho (show 3 ∈ masses L by simp [hl])
      exact ⟨rfl,rfl,rfl,rfl,z,0,hz,hz',h₀⟩
    exact ⟨rfl,rfl,rfl,rfl,Sixfold.pair (hH.col_ne T.bp) ho hl⟩
  obtain ⟨rfl,rfl⟩ := Sixfold.same path T (by decide)
  obtain ⟨hl,hd,hh₁,hh₂⟩ := hH.normalized T
  obtain ⟨g,hg,hz⟩ := order_factor h.data.monic.ne_zero a
  rw [ha] at hg
  obtain ⟨J',hJ,hjac⟩ := Cluster.source h' T u
  exact ⟨_,_,_,t,b,_,_,hz,hJ,h.nonzero,hne,hl,hd,(GD.unit_order (hH.col_ne T.bp) t).trans ht,
    (GD.unit_order (hH.col_ne T.bp) b).trans hb,
    paired_border T.first h.data.axis.first hg hl hd hh₁,
    paired_border T.second h.data.axis.second hg hl hd hh₂,hjac,h'.child T u hH t ht (by decide),
    h'.child T u hH b hb (by decide),fun _ _ _ _ => h.pair_zoom T _ _ _ _ _ _⟩

end J2.TwoEighty
