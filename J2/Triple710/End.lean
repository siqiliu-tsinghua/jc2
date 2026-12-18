module

public import J2.Triple710.Pair
public import J2.Poles.Selection
public import J2.Path.OrbitRange
public import J2.Poles.Angle

/-! # The thirteenth entry for a split of type 7 to 10 -/

@[expose] public section
noncomputable section
namespace J2.Triple710
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R H B T : Plane K} {z a J v : K} {f g : Polynomial K} {m : ℕ}

theorem single (h : Face 7 10 4 3 8 P Q f J) (hz : f.rootMultiplicity a = 3)
    (hf : f = (X-C a)^3*g) (hv : Value (center a P) (center a Q) 21 128 13 v) :
    Law J (g.eval a) v := by
  obtain ⟨A,B,W,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered a) (by decide +kernel) (by decide : Nat.Coprime 13 10) rfl (d := 1) rfl
    (by decide) rfl (by decide) hf hv
  exact terminal (by simpa using he : EndForm 7 10 3 10 A B (g.eval a) (10*J)) h.jn hd hr ht

/-- Any nonzero contribution through index thirteen comes from a triple and
appears at index thirteen, also after other factors have been peeled away. -/
theorem active (h : Face 7 10 4 3 8 P Q f J)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3)
    (hp : Piece P Q B T (7*m) 128) (hb : border B = g^7) (hg : g ≠ 0)
    (hm : 0 < m) {i : ℕ} (hi : i ≤ 13) (hv : entry T i (7*m-1) ≠ 0) :
    i = 13 ∧ ∃ w, g.rootMultiplicity w = 3 ∧ f.rootMultiplicity w = 3 := by
  obtain ⟨w,n,U,W,hn,_,h₁,h₂,hw,hu,he⟩ := hp.local_pole (by omega) (by omega) hv
  rw [hb,order_pow hg] at h₁
  rw [h.first,order_pow h.monic.ne_zero] at h₂
  rcases hs w with hl | ht
  · have := hw.weight hn hu (by omega : i+2*(7*4) < 128) he (h.source.centered w) (by omega)
    have h₃ : n = 7 := by omega
    rw [h₃] at this
    omega
  have h₃ : n = 21 := by omega
  rw [h₃] at hw hu he
  refine ⟨?_,w,by omega,ht⟩
  by_contra hi'
  have hh : Value (center w P) (center w Q) 21 128 i (entry W i 20) := ⟨U,W,hw,hu,rfl⟩
  obtain ⟨_,_,path,_,t⟩ := (h.chart ht (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 13 10) rfl
  exact he ((hh.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
    (by omega) (by decide))

theorem thirteenth (h : Face 7 10 4 3 8 P Q f J) (hz : f.rootMultiplicity z = 3)
    (h₀ : f.rootMultiplicity 0 = 1)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3)
    (hp : Piece P Q B R (7*8) 128) (hb : border B = border P) : entry R 13 55 ≠ 0 := by
  intro hv
  have hz₀ : z ≠ 0 := fun e => by rw [e,h₀] at hz; contradiction
  obtain ⟨g,U,V,v,gm,gd,gu,hg,hV,e₁,hv₁,he⟩ := hp.at_root (hb.trans h.first)
    h.monic h.degree hz (by decide) (by decide) (by decide) (by decide : 13 < 128)
  have cv := single h hz hg hv₁
  have hh : entry V 13 (7*(8-3)-1) ≠ 0 :=
    fun e => cv.ne h.jn (by rw [show entry R 13 (7*8-1) = 0 from hv,e,add_zero] at he; exact he.symm)
  obtain ⟨_,w,hw,hw'⟩ := active h hs hV e₁ gm.ne_zero (by decide) (by decide) hh
  have hw₀ : w ≠ 0 := fun e => by rw [e,h₀] at hw'; contradiction
  have hzw : z ≠ w := by
    rintro rfl
    rw [rootMultiplicity_eq_zero gu] at hw
    contradiction
  obtain ⟨t,U',V',v',tm,td,tu,ht,hV',e₂,hv₂,he'⟩ := hV.at_root e₁
    gm gd hw (by decide) (by decide) (by decide) (by decide : 13 < 128)
  have hzero : entry V' 13 (7*(8-3-3)-1) = 0 := by
    by_contra hn
    obtain ⟨_,x,hx,_⟩ := active h hs hV' e₂ tm.ne_zero (by decide) (by decide) hn
    have := order_le_degree t x
    omega
  rw [show entry R 13 (7*8-1) = 0 from hv,he',hzero,add_zero] at he
  have hv' : v' = -v := by linear_combination -he
  have ht₀ : t.rootMultiplicity 0 = 1 := by
    rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero z)) gm.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,hz₀]),zero_add,ht,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero w)) tm.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,hw₀]),zero_add] at h₀
    exact h₀
  obtain ⟨p,hp,hpn⟩ := order_factor tm.ne_zero 0
  rw [ht₀,map_zero,sub_zero,pow_one] at hp
  have hpm := monic_X.of_mul_monic_left (show (X*p).Monic by rwa [← hp])
  rw [hp,monic_X.natDegree_mul hpm,natDegree_X] at td
  let x := -p.coeff 0
  have hpx : p = X-C x := by rw [show x = -_ from rfl,map_neg,sub_neg_eq_add]; exact hpm.eq_X_add_C (by omega)
  have hx : x ≠ 0 := neg_ne_zero.mpr (by rw [coeff_zero_eq_eval_zero]; exact hpn)
  rw [hpx] at hp
  have hzx : z ≠ x := fun e => gu (by rw [ht,hp,e]; simp)
  have hwx : w ≠ x := fun e => tu (by rw [hp,e]; simp)
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨y,w',hM⟩ := OneFortyFour.four_moments hS h.monic h.degree (by rw [hg,ht,hp]) hx hz₀ hw₀ hzx hwx hzw
  have hf' : f = (X-C w)^3*((X-C z)^3*t) := by rw [hg,ht]; ring
  have cv' := single h hw' hf' hv₂
  rw [ht,hp,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_mul,eval_X,eval_sub,eval_X,eval_C] at cv
  rw [hv',hp,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_mul,eval_X,eval_sub,eval_X,eval_C] at cv'
  exact no_pair hx hz₀ hw₀ hzw h.jn hM cv cv'

theorem exclude (h : Branch P Q H z 36 7 10 28 8 4 1 4 3 3) : False := by
  obtain ⟨_,_,_,_,hd,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨hz,hs⟩ := h.orbit_range (l := 1) (by decide) (by decide +kernel)
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  exact thirteenth hd.toFace hz (by omega) hs (hd.table.forward 128) rfl
    (hd.vanish (E := 252) (F := 360) (i := 13) (u := 112) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))

end J2.Triple710
