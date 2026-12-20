module

public import J2.FourHundred.AxisWidth
public import J2.Residue.ReadZoom
public import J2.Residue.CarryPowers
import J2.Residue.Regular
import J2.Residue.LevelZero
import J2.Residue.RootSum

/-! # Splitting a weighted coefficient between the two translated columns -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

theorem translate_value (h : Value P Q m N i v) (hm : 0 < m) (hp : p.eval 0 = 0) :
    Value (translateY p P) (translateY p Q) m N i v := by
  obtain ⟨B,R,hw,hb,hr⟩ := h
  obtain ⟨V,H,Z,T,hc,h₁,h₂⟩ := hw.data
  have hR : Bound (axis 1) R (↑(m-1:ℕ)) := by
    rw [Nat.cast_sub hm,Nat.cast_one]
    exact hw.low
  refine ⟨translateY p B,translateY p R,⟨⟨hw.monic.bound.translateY p,
    (hw.monic.bound.translateY_top p).trans hw.monic.top⟩,?_,
    translateY p V,translateY p H,translateY p Z,translateY p T,
    by rwa [translateY_border hp,translateY_border hp],?_,?_⟩,
    (translateY_border hp _).trans hb,?_⟩
  · simpa only [Nat.cast_sub hm,Nat.cast_one] using hR.translateY p
  · simp [translateY,h₁]
  · simp [translateY,h₂]
  · rw [← slice_coeff,hR.translateY_top p,slice_coeff,hr]

theorem value_at (h : Value (center z P) (center z Q) m N i v)
    (hm : 0 < m) (hp : p.eval 0 = z) :
    Value (translateY p P) (translateY p Q) m N i v := by
  have he (W : Plane K) : translateY (p-C z) (center z W) = translateY p W := by
    simp [translateY,center,subst_subst,add_assoc]
  simpa only [he] using translate_value h hm (p := p-C z) (by simp [hp])

theorem path_move {r s c k : ℕ} (h : Shifts r s c k (center z P) (center z Q) U V) :
    ∃ q : K[X], q.eval 0 = z ∧ translateY q P = U ∧ translateY q Q = V := by
  induction h with
  | refl => exact ⟨C z,by simp,by simp [translateY,center],by simp [translateY,center]⟩
  | @push U V H i t _ tie _ _ _ ih =>
    obtain ⟨q,hq,rfl,rfl⟩ := ih
    exact ⟨C t*X^i+q,by simp [tie.ap.ne',hq],by simp [translateY,subst_subst,shiftY,
      subst_along,add_assoc],by simp [translateY,subst_subst,shiftY,subst_along,add_assoc]⟩

open scoped Classical in
theorem Side.separate [IsAlgClosed K] (g : Side P Q z J)
    (hp : p.eval 0 = 0) (hq : q.eval 0 = z)
    (hU : Level (dir 1 3) U (m*10)) (hV : Level (dir 1 3) V (n*10))
    (hu : border U = (pair z)^m) (hm : 0 < m)
    (hG : Level (dir 1 3) G j)
    (hi : (j+n*10)*3 < i+(m*10-1)*3) (hN : i < N) :
    ∃ v : K, Value (translateY p U) (translateY p G * translateY p V) (m*3) N i v ∧
      Value (translateY q U) (translateY q G * translateY q V) (m*7) N i (-v) := by
  have h₁ : Level (dir 1 3) (G*V) (j+n*10) := by
    unfold Level
    rw [Nat.cast_add,add_mul]
    exact hG.mul hV
  have hv : AtIndex U (G*V) (m*10) N i 0 :=
    above_level hU h₁ (by rw [hu]; exact pow_ne_zero _ g.monic.ne_zero)
      (by rw [hu,natDegree_pow,g.degree]) (by omega) (by decide) hi
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (by simpa using hu) one_ne_zero
    g.monic g.degree hm (by decide) hN
  have hr : (pair z).roots.toFinset = {0,z} := by
    ext a
    rw [Multiset.mem_toFinset,mem_roots g.monic.ne_zero]
    simp [pair,IsRoot,sub_eq_zero]
  rw [hr,Finset.sum_pair (Ne.symm g.nz)] at he
  have h₀ := hw 0 ((rootMultiplicity_pos g.monic.ne_zero).mp (by rw [g.mark]; decide))
  have hz := hw z ((rootMultiplicity_pos g.monic.ne_zero).mp (by rw [g.far]; decide))
  rw [g.mark] at h₀
  rw [g.far,eq_neg_of_add_eq_zero_right he] at hz
  exact ⟨w 0,by simpa only [map_mul] using value_at h₀ (by omega) hp,
    by simpa only [map_mul] using value_at hz (by omega) hq⟩

end J2.FourHundred.Axis
