module

public import J2.Wide378.Thirty.Window
public import J2.Residue.ReadZoom
public import J2.Residue.RationalWeight
public import J2.Wide378.Thirty.Aligned
public import J2.OneFifty.Endgame
public import J2.DoubleRim.Residue
public import J2.Residue.ConjugatePair

/-! # Transport of a vanishing test to the terminal initial form -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] {P Q F G H : Plane K} {f g : K[X]}
    {b d J z α β j : K} {n : ℕ}

private theorem undo (P : Plane K) (t b : K) :
    subst (x K) (shiftY 1 (-b)) (center t (tilt b P)) = center t P := by
  simp [shiftY,center,tilt,subst_subst,add_assoc,add_left_comm,add_comm]

private theorem read_factor (he : zoom 1 2 F = x K^n*G) :
    Bound (inward ↑(1:ℕ) ↑(2:ℕ)) F (-((↑(1:ℕ):ℤ)*n)) ∧ focus 1 2 n F = G := by
  have ht : Bound (inward ↑(1:ℕ) ↑(2:ℕ)) F (-(n:ℤ)) := by
    intro w hw
    have hn : entry F (w 0) (w 1) ≠ 0 := by
      rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hw
    rw [← entry_zoom 1 (by decide : 0 < 2),he] at hn
    rw [wt_inward]
    by_contra! hh
    exact hn (entry_x_pow_mul (by omega) _ _)
  refine ⟨by simpa using ht,mul_left_cancel₀
    (pow_ne_zero n (show x K ≠ 0 from MvPolynomial.X_ne_zero 0)) ?_⟩
  simpa only [focus,Nat.cast_one,one_mul] using! (zoom_eq ht).symm.trans he

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.origin {v : K} (h : Frame P Q f 1 J) (hd : x K^12 ∣ zoom 3 1 F)
    (hv : Value P (F*Q) 12 256 32 v) : v = 0 := by
  have hq : Bound (inward ↑(3:ℕ) ↑(1:ℕ)) Q (-(↑(54:ℕ):ℤ)) := h.rightLow
  have hg : x K^(12+54) ∣ zoom 3 1 (F*Q) := by
    rw [map_mul,pow_add,zoom_eq hq]
    exact mul_dvd_mul hd (dvd_mul_right _ _)
  by_contra hn
  exact absurd (hv.zoom_min hn (by decide) (by decide) (by decide) h.leftLow hg
    (by decide)) (by decide)

omit [CharZero K] in
theorem Frame.at_one (h : Frame P Q f 1 J)
    (w : Window (tilt b P) (tilt b Q) f d)
    (hf : Rim 13 (tilt b F) d) (ho : x K^12 ∣ zoom 3 1 F) :
    Value (center 1 P) (center 1 (F*Q)) 60 256 32 0 := by
  classical
  have hm : MonicY (tilt b P) 72 := Approx.monic_level (h.leftHigh.tilt (by decide) b)
    (by decide) (by rw [w.first]; exact h.monic.pow _) (by rw [w.first,natDegree_pow,h.degree])
  have hv := Rim.vanish (i := 32) hm w.leftRim (hf.mul w.rightRim)
    (by decide) (by decide) (by decide) 256
  rw [← map_mul] at hv
  obtain ⟨v,hs,hw⟩ := AtIndex.root_sum (r := 2) (m := 36) hv (c := 1)
    (by rw [map_one,one_mul,w.first]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hx (t : K) (ht : 0 < f.rootMultiplicity t) :
      Value (center t P) (center t (F*Q)) (2*f.rootMultiplicity t) 256 32 (v t) := by
    have hu := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp ht)
    simpa only [undo] using hu.shift (by omega) (by decide : 0 < 1) (-b)
  have hz := hx 0 (by rw [h.axis]; decide)
  simp [center,subst_id,h.axis] at hz
  have hs' : f.roots.toFinset = {0,1} := by
    ext t
    rw [GD.root_mem h.monic.ne_zero,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun ht => ?_,?_⟩
    · by_contra! hn
      have hh := three_orders h.monic.ne_zero hn.1 hn.2 zero_ne_one
      rw [h.axis,h.root,h.degree] at hh
      omega
    rintro (rfl | rfl)
    · rw [h.axis]; decide
    rw [h.root]; decide
  rw [hs',Finset.sum_pair zero_ne_one,h.origin ho hz,zero_add] at hs
  have := hx 1 (by rw [h.root]; decide)
  rwa [hs,h.root] at this

theorem Pair.heavy (h : Pair P Q g z J) (hp : Character 1 2 0 P)
    (hq : Character 1 2 0 (G*Q)) (hv : AtIndex P (G*Q) 60 256 11 0) :
    Value (center z P) (center z (G*Q)) 22 256 11 0 := by
  classical
  obtain ⟨v,hs,hw⟩ := AtIndex.root_sum (r := 2) (m := 30) hv (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hx (t : K) (ht : t^2 = z^2) :
      Value (center t P) (center t (G*Q)) 22 256 11 (v t) := by
    have hh := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.roots t ht]; decide))
    rwa [h.roots _ ht] at hh
  have he : v z = v (-z) := agree hp hq (by decide) (a := 1)
    (by decide) (by decide) (by decide) (by decide) h.unit (neg_sq z) (hx z rfl) (hx _ (neg_sq z))
  have ht : ({z,-z} : Finset K) ⊆ g.roots.toFinset := by
    intro t ht
    have hc : t^2 = z^2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp
    exact (GD.root_mem h.monic.ne_zero).mpr (by rw [h.roots _ hc]; decide)
  rw [← Finset.sum_subset ht,Finset.sum_pair (neg_ne_self.mpr h.unit).symm] at hs
  · rw [show (0:K) = v z by linear_combination -(he+hs)/2]; exact hx z rfl
  intro t ht hn
  have hm := (GD.root_mem h.monic.ne_zero).mp ht
  have hc := h.rest t (by simpa [sq_eq_sq_iff_eq_or_eq_neg] using hn)
  obtain ⟨B,R,hr,hb,hr'⟩ := hw _ ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
  by_contra! h₀
  have hq' : RationalSource P (G*Q) 12 18 3 :=
    ⟨P,1,12,by decide,(pow_one _).symm,rfl,h.source.multiple _⟩
  have := hr.rational_weight (by omega) hb (by decide : 11+2*12 < 256)
    (hr'.trans_ne h₀) (hq'.centered t) (by omega)
  omega

theorem Aligned.transport (s : Aligned P Q g α β j) (h : Frame P Q f 1 J)
    (w : Window (tilt b P) (tilt b Q) f d)
    (hf : Rim 13 (tilt b F) d) (ho : x K^12 ∣ zoom 3 1 F)
    (hg : zoom 1 2 (center 1 F) = x K^22*G)
    (hh : zoom 1 2 (center 1 G) = x K^10*H) :
    AtIndex (focus 1 2 22 (center 1 (childAt 60 α P)))
      (H*focus 1 2 33 (center 1 (childAt 90 β Q))) 22 160 0 0 := by
  have hv := h.at_one w hf ho
  rw [map_mul,← pow_one (center 1 Q)] at hv
  obtain ⟨hu,he⟩ := read_factor hg
  obtain ⟨ht,hc⟩ := hv.next_weight (by decide) (by decide : 0 < 1) (by decide : 0 < 2)
    (n := 90) (u := 1) (F := 0) s.left s.right hu (j := 11) (M := 256)
    (by decide) (by decide)
  rw [he,pow_one] at ht hc
  have hp := Bound.focus_character (m := 60) (a := 1) (b := 2) (u := 1)
    s.left (by decide) (by decide) (by decide)
  have hz := s.pair.heavy (G := G) (hp.scale α)
    (by rw [childAt,mul_left_comm]; exact (hc (by decide) (by decide)).scale β)
    (by rw [childAt,childAt,mul_left_comm]; exact ht.scale_zero s.small β)
  have t := s.pair.terminal (t := 1) rfl
  obtain ⟨hu',he'⟩ := read_factor hh
  rw [map_mul,← pow_one (center 1 (childAt 90 β Q))] at hz
  obtain ⟨hw,_⟩ := hz.next_weight (by decide) t.ap t.bp t.first t.second hu'
    (j := 0) (M := 160) (u := 1) (F := 0) (by decide) (by decide)
  rwa [he',pow_one] at hw

end J2.Wide378.Thirty
