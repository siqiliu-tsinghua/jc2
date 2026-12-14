module

public import J2.OneFortyFour.Symmetric
public import J2.Poles.Selection
public import J2.Path.OrbitRange

/-! # Noncancellation for the two triple-point configurations of a column of height eight -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R H B T : Plane K} {z a J v : K} {f g : Polynomial K} {m : ℕ}

theorem single (h : Face 3 4 4 3 8 P Q f J) (hz : f.rootMultiplicity a = 3)
    (hf : f = (X-C a)^3*g) (hu : g.eval a ≠ 0)
    (hv : Value (center a P) (center a Q) 9 40 5 v) : TripleLaw J (g.eval a) v :=
  triple_value (h.chart hz (by decide)) h.first h.second (h.centered a)
    (by decide) rfl rfl (by decide +kernel) (by decide) hf hu hv

/-- Any nonzero contribution through index five comes from a triple and
appears at index five, also after other factors have been peeled away. -/
theorem active (h : Face 3 4 4 3 8 P Q f J)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3)
    (hp : Piece P Q B T (3*m) 40) (hb : border B = g^3) (hg : g ≠ 0)
    (hm : 0 < m) {i : ℕ} (hi : i ≤ 5) (hv : entry T i (3*m-1) ≠ 0) :
    i = 5 ∧ ∃ w, g.rootMultiplicity w = 3 ∧ f.rootMultiplicity w = 3 := by
  obtain ⟨w,n,U,W,hn,_,h₁,h₂,hw,hu,he⟩ := hp.local_pole (by omega) (by omega) hv
  rw [hb,order_pow hg] at h₁
  rw [h.first,order_pow h.monic.ne_zero] at h₂
  rcases hs w with hl | ht
  · have := hw.weight hn hu (by omega : i+2*(3*4) < 40) he (h.source.centered w) (by omega)
    have h₃ : n = 3 := by omega
    rw [h₃] at this
    omega
  have h₃ : n = 9 := by omega
  rw [h₃] at hw hu he
  refine ⟨?_,w,by omega,ht⟩
  by_contra hi'
  have hh : Value (center w P) (center w Q) 9 40 i (entry W i 8) := ⟨U,W,hw,hu,rfl⟩
  obtain ⟨_,_,path,_,t⟩ := (h.chart ht (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 4) rfl
  exact he ((hh.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
    (by omega) (by decide))

theorem fifth (h : Face 3 4 4 3 8 P Q f J) (hz : f.rootMultiplicity z = 3)
    (h₀ : f.rootMultiplicity 0 = 1)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3)
    (hp : Piece P Q B R (3*8) 40) (hb : border B = border P) : entry R 5 23 ≠ 0 := by
  intro hv
  have hz₀ : z ≠ 0 := fun e => by rw [e,h₀] at hz; contradiction
  obtain ⟨g,U,V,v,gm,gd,gu,hg,hV,e₁,hv₁,he⟩ := hp.at_root (hb.trans h.first)
    h.monic h.degree hz (by decide) (by decide) (by decide) (by decide : 5 < 40)
  have cv := single h hz hg gu hv₁
  have hh : entry V 5 (3*(8-3)-1) ≠ 0 :=
    fun e => cv.ne h.jn (by rw [show entry R 5 (3*8-1) = 0 from hv,e,add_zero] at he; exact he.symm)
  obtain ⟨_,w,hw,hw'⟩ := active h hs hV e₁ gm.ne_zero (by decide) (by decide) hh
  have hw₀ : w ≠ 0 := fun e => by rw [e,h₀] at hw'; contradiction
  have hzw : z ≠ w := by
    rintro rfl
    rw [rootMultiplicity_eq_zero gu] at hw
    contradiction
  obtain ⟨t,U',V',v',tm,td,tu,ht,hV',e₂,hv₂,he'⟩ := hV.at_root e₁
    gm gd hw (by decide) (by decide) (by decide) (by decide : 5 < 40)
  have hzero : entry V' 5 (3*(8-3-3)-1) = 0 := by
    by_contra hn
    obtain ⟨_,x,hx,_⟩ := active h hs hV' e₂ tm.ne_zero (by decide) (by decide) hn
    have := order_le_degree t x
    omega
  rw [show entry R 5 (3*8-1) = 0 from hv,he',hzero,add_zero] at he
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
  obtain ⟨y,w',hM⟩ := four_moments hS h.monic h.degree (by rw [hg,ht,hp]) hx hz₀ hw₀ hzx hwx hzw
  have hf' : f = (X-C w)^3*((X-C z)^3*t) := by rw [hg,ht]; ring
  have hn : eval w ((X-C z)^3*t) ≠ 0 := by
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzw.symm)) tu
  have cv' := single h hw' hf' hn hv₂
  rw [ht,hp,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_mul,eval_X,eval_sub,eval_X,eval_C] at cv
  rw [hv',hp,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_mul,eval_X,eval_sub,eval_X,eval_C] at cv'
  exact no_pair hx hz₀ hw₀ hzw h.jn hM cv cv'

theorem exclude108 (h : Branch P Q H z 36 3 4 28 8 4 1 4 3 3) : False := by
  obtain ⟨_,_,_,_,hd,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨hz,hs⟩ := h.orbit_range (l := 1) (by decide) (by decide +kernel)
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  exact fifth hd.toFace hz (by omega) hs (hd.table.forward 40) rfl
    (hd.vanish (E := 108) (F := 144) (i := 5) (u := 40) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))

end J2.OneFortyFour
