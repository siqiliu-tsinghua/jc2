module

public import J2.FourHundred.FifteenThreeEleven
public import J2.FourHundred.AxisGap

/-! # Sharp decay of the simple quotient on track 23 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem monic_gap (hp : f.natDegree = 21) (hq : g.natDegree = 35)
    (h : Axis.Gap 21 f g) : Axis.Gap 21 (GD.unitLeading f) (GD.unitLeading g) := by
  obtain ⟨R,hd,hr,T,ht⟩ := h
  let a := f.leadingCoeff⁻¹
  let b := g.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (by
    intro e; rw [e,natDegree_zero] at hp; contradiction))
  have hb : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (by
    intro e; rw [e,natDegree_zero] at hq; contradiction))
  refine ⟨R*C b,by rwa [degree_mul_C hb],by rw [coeff_mul_C,hr,zero_mul],
    C a⁻¹*T*C b,?_⟩
  have he : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  change g*C b-R*C b = f*C a*(C a⁻¹*T*C b)
  linear_combination C b*ht-f*T*C b*he

theorem seven_first (h : Chart P Q 3 5 5 7 7)
    (hv : Value P Q 21 128 9 0) : False := by
  have t := Fourth.tip h
  obtain ⟨J,hn,g⟩ := h.monic_end t (δ:=4) rfl (by decide) rfl (by decide) (by decide) (by decide)
  apply Axis.no_gap g hn
  apply monic_gap (h.first.column_degree t.ap t.bp t.first) (h.second.column_degree t.ap t.bp t.second)
  rw [← one_mul Q] at hv
  exact Axis.read hv (d:=0) (W:=1) (t:=1) (by decide) t.ap t.bp t.first t.second
    (by simp) (by simp) one_ne_zero rfl (by decide) (h.first.column_degree t.ap t.bp t.first)

theorem double_first (h : Chart P Q 3 5 5 7 2)
    (hv : Value P Q 6 128 9 v) : v = 0 := by
  obtain ⟨U,V,path,_,g⟩ := h.forced (a:=11) (b:=5) (by decide +kernel) (by decide) rfl
  have hw := hv.shifts (by decide) path
  rw [← one_mul V] at hw
  exact Axis.earlier hw (d:=0) (by decide) g.ap g.bp g.first g.second (by simp) (by decide)
    (by decide)

theorem Fourth.first (h : Fourth P Q U V f L) (hv : AtIndex (innerP U) (innerQ V) 45 128 9 0) :
    False := by
  obtain ⟨a,ha,he⟩ := h.sheet.left
  obtain ⟨w,hw,hw'⟩ := hv.root_sum he ha h.sheet.monic h.sheet.degree
    (by decide) (by decide) (by decide)
  have hf := h.sheet.monic.ne_zero
  have hz := (rootMultiplicity_pos hf).mp (by rw [h.orbit.order_zero]; decide)
  rw [Finset.sum_eq_single_of_mem 0 ((GD.root_mem hf).mpr
      (by rw [h.orbit.order_zero]; decide))] at hw
  · have hu := hw' 0 hz
    rw [hw,h.orbit.order_zero] at hu
    exact seven_first (h.sheet.chart 0 h.orbit.order_zero (by decide)) hu
  intro t ht hn
  have hr := (rootMultiplicity_pos hf).mp ((GD.root_mem hf).mp ht)
  have h₂ := h.order hr hn
  have hu := hw' t hr
  rw [h₂] at hu
  exact double_first (h.sheet.chart t h₂ (by decide)) hu

theorem Pair.forty_one (h : Pair P Q f z J)
    (u : Fourth (center z P) (center z Q) U V g L) (hv : AtIndex P Q 60 512 41 0) :
    False := by
  obtain ⟨w,hw,hw'⟩ := hv.root_sum (r:=3) (c:=1) (by simpa using h.first) one_ne_zero
    h.monic h.degree (by decide) (by decide) (by decide)
  rw [h.sites,Finset.sum_pair (Ne.symm h.nz)] at hw
  have h₀ := hw' 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.light]; decide))
  have hz := hw' z ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.heavy]; decide))
  rw [h.light] at h₀
  rw [h.heavy] at hz
  have he : w 0 = 0 := by
    obtain ⟨β,hβ,hp,hq⟩ := h.arc
    have ht := Axis.value_at h₀ (by decide) hβ
    rw [← one_mul (translateY β Q)] at ht
    exact Axis.earlier ht (a:=4) (b:=1) (n:=25) (d:=0) (by decide) (by decide) (by decide)
      hp hq (by simp) (by decide) (by decide)
  rw [he,zero_add] at hw
  rw [hw] at hz
  have ht := hz.shifts (by decide) u.path
  exact u.first (ht.zoom_to (by decide) u.tie.ap u.tie.bp u.tie.first
    (Axis.zoom_row u.tie.second) rfl (by decide))


end J2.FourHundred.FifteenThree
