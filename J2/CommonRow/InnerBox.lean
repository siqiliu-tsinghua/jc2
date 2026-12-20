module

public import J2.CommonRow.Lower
public import J2.CommonRow.Ramified
public import J2.IntegralAxis.Lower
import J2.Orbit363.Return
import J2.OneFortyFour.Column

/-! # Preserving the ramified inner face when lowering an exterior side -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q U V H Z : Plane K} {z J α β : K} {f : K[X]}
    {m n r s w v a d e k b B D g u l c M i q : ℕ}

/-- These are the two pieces of information about the outer column used
when we pass back to the original (unramified) variables. -/
structure Inner (a v m : ℕ) (P U : Plane K) : Prop where
  width : Bound (inward a 1) P (-((a:ℤ)*m))
  link : ∃ α : K, α ≠ 0 ∧ MvPolynomial.C α*focus a 1 m P = ramify v U

theorem inner (hp : Bound (mixed u v) P ↑(r*D:ℕ)) (hu : Bound (mixed w 1) P ↑(r*d:ℕ))
    (hv : u = v*w+a) (hd : D = v*d+a*B) (hα : α ≠ 0) (hβ : β ≠ 0) :
    Inner a v (r*B) (MvPolynomial.C α*reindex (mixed u v) ↑(r*D:ℕ) 1 P)
      (MvPolynomial.C β*columnAt w (r*d) P) := by
  obtain ⟨h₁,h₂⟩ := gap hp hu hv hd α
  refine ⟨h₁,β/α,div_ne_zero hβ hα,?_⟩
  rw [h₂,map_mul,map_mul,ramify_C,ramify_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ hα]

theorem Inner.shift (h : Inner a v m P U) (z : K) (n : ℕ) :
    Inner a v m (subst (x K) (shiftY (a+v*n) z) P) (subst (x K) (shiftY n z) U) := by
  obtain ⟨hw,α,ha,he⟩ := h
  obtain ⟨h₁,h₂⟩ := Orbit363.shift_focus hw z (v*n)
  refine ⟨h₁,α,ha,?_⟩
  rw [h₂,← show subst (x K) (shiftY (v*n) z) (MvPolynomial.C α) = MvPolynomial.C α by simp,
    ← map_mul,he]
  simp only [ramify,zoom,pow_zero,one_mul,subst_subst,subst_x,shiftY,map_add,map_mul,
    map_pow,subst_y,subst_C,pow_mul]

theorem Inner.axis_bound (h : Inner a v m P U) (hv : 0 < v) (he : a*n = a*m+v*d)
    (hp : Level (dir 1 a) P n) : Bound (axis 0) U d := by
  have hu : Bound (axis 0) (focus a 1 m P) (↑(v*d:ℕ)) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := reindex_hit ht
    have hd := hp _ hj
    rw [wt_dir,dir_one,mul_one,mul_comm (n:ℤ),mul_comm (↑(j 1):ℤ)] at hd
    have hh : (a:ℤ)*n = (a:ℤ)*m+v*d := by exact_mod_cast he
    rw [wt_axis,idx_left,Nat.cast_one,Int.toNat_of_nonneg (sub_nonneg.mpr (h.width _ hj)),
      wt_inward,one_mul,Nat.cast_mul]
    omega
  obtain ⟨α,_,hh⟩ := h.link
  have h' := hu.C_mul α
  rw [hh] at h'
  intro j hj
  have ht : idx (v*j 0) (j 1) ∈ (ramify v U).support := by
    apply MvPolynomial.mem_support_iff.mpr
    change entry (zoom 0 v U) (v*j 0) (j 1) ≠ 0
    have hh' := entry_zoom 0 hv U (j 0) (j 1)
    rw [zero_mul,add_zero] at hh'
    rw [hh',entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hj
  have hb := h' _ ht
  rw [wt_axis,idx_left] at hb
  rw [wt_axis]
  exact_mod_cast Nat.le_of_mul_le_mul_left (Nat.cast_le.mp hb) hv

variable [CharZero K] [IsAlgClosed K] {F : K[X]}

/-- Both faces after lowering, with their common change of variables. -/
structure Joined (r s D c b a v B : ℕ) (P Q U V : Plane K) (F : K[X]) : Prop where
  outer : ∃ J, Face r s D c b P Q F J
  left : Level (dir 1 a) P (r*b)
  right : Level (dir 1 a) Q (s*b)
  first : Inner a v (r*B) P U
  second : Inner a v (s*B) Q V
  ap : 0 < a
  vp : 0 < v
  bp : 0 < B
  less : B < b
  zero : F.rootMultiplicity 0 = B

theorem Exterior.join (h : Exterior r s D c b i a P Q F J)
    (hp : Level (dir 1 l) P (r*b)) (ha : a ≤ l)
    (hv : 0 < v) (hB : 0 < B) (hb : B < b) (hz : F.rootMultiplicity 0 = B) (hq : v ∣ a+q)
    (hg : Grid P q v (↑(r*D:ℕ)))
    (h₁ : Inner a v (r*B) P U) (h₂ : Inner a v (s*B) Q V)
    (hf : Face r s d e B U V f α) :
    ∃ U V T W, Face r s d e B U V f α ∧ Joined r s D c b a v B T W U V F := by
  have h₀ : (v:ℤ) ∣ q*(↑(r*b:ℕ))+(↑(r*D:ℕ)) := by
    have he : q*(r*b)+r*D = (a+q)*(r*b) := by rw [h.height]; ring
    exact_mod_cast (he.symm ▸ dvd_mul_of_dvd_left hq (r*b) : v ∣ q*(r*b)+r*D)
  obtain ⟨T,W,hE,⟨_,U',V',h₁',h₂',h'⟩,hT,hW⟩ := h.lower_rows
    (fun T W => Grid T q v (↑(r*D:ℕ)) ∧
      ∃ U V, Inner a v (r*B) T U ∧ Inner a v (s*B) W V ∧ Face r s d e B U V f α)
    (by
      intro T W j z hj hr he
      by_cases hz : z = 0
      · simpa [hz,shiftY] using he
      obtain ⟨hg',U',V',h₁',h₂',h'⟩ := he
      have hm := IntegralAxis.aligned_mod hg' hr hz h.positive.1 h₀
      have hn : v ∣ j-a := by
        rw [show j-a = j+q-(a+q) by omega]
        exact Nat.dvd_sub hm hq
      obtain ⟨n,hn⟩ := hn
      obtain rfl : j = a+v*n := by omega
      have hn' : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < v*n)
      exact ⟨hg'.shift hm z,_,_,h₁'.shift z n,h₂'.shift z n,shear_face h' hn' z⟩)
    ⟨hg,U,V,h₁,h₂,hf⟩ ha hp
  exact ⟨U',V',T,W,h',⟨J,hE.toFace⟩,hT,hW,h₁',h₂',h.positive.2,
    hv,hB,hb,hz⟩

/-- An integral exterior height with the same slope as the inward change
of variables gives sharp horizontal degree bounds at the crossing. -/
theorem branch_join {A : ℕ} (h : Branch P Q H z g r s M B w 1 d e k)
    (t : PositiveSide P Q Z r s g A b M B u v l D c)
    (hz' : ∃ x, (v*d).Coprime ((col H).rootMultiplicity x))
    (hu : u = v*w+a) (hd : D = v*d+a*B)
    (hn : (r+s)*D-c+a = (r+s)*(a*B)+((r+s)*d-e)*v)
    (hr : D*(((r+s)*d-e)*v) < ((r+s)*D-c)*(v*d))
    (hi : i*(v*d) = D*(((r+s)*d-e)*v))
    (hb : D = b*a) (hc : a < c) (he : D+v*g = b*(u+v))
    (hq : v ∣ a+q)
    (step : ∀ j : ℕ, (↑(r*D:ℕ):ℤ) ∣ (↑(s*D:ℕ):ℤ)*j →
      (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*j → (↑(r*D:ℕ):ℤ) ∣ (i:ℤ)*j → r*b ∣ j) :
    ∃ U V J T W, Face r s d e B U V (GD.unitLeading (col H)) J ∧
      Joined r s D c b a v B T W U V (GD.unitLeading (col Z)) := by
  obtain ⟨α,β,J,hα,hβ,hg⟩ := t.coordinates
  have hz := (GD.unit_order t.col_ne 0).trans t.col_zero
  have h₁ : 0 < B := lt_of_lt_of_le (by decide) h.edge.height
  have h₂ : B < b := by rw [t.rise]; exact Nat.lt_add_of_pos_right (Nat.mul_pos t.vp' t.pos)
  obtain ⟨j,hj⟩ := CommonRow.index hg (z := 0) (by rwa [hz]) (by rwa [hz])
  have hj' := hj.crossing_covered h t.first.bound t.second.bound hα hβ hz hu hd t.vp'
    rfl hn hr hz' hg.equation hg.jn
  have hji : j = i := Nat.mul_right_cancel (Nat.mul_pos t.vp' h.chart.dp) (hj'.trans hi.symm)
  subst j
  have hE : Exterior r s D c b i a (MvPolynomial.C α*reindex (mixed u v) ↑(r*D:ℕ) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) ↑(s*D:ℕ) 1 Q) (GD.unitLeading (col Z)) J :=
    ⟨hg,hj,hb,hc,⟨0,by rwa [hz],by rwa [hz]⟩,step⟩
  have hl := (Cover.level rfl he h.degrees.left t.first.bound).C_mul α
  have huq : v ∣ u+q := by rw [hu,add_assoc]; exact dvd_add (dvd_mul_right _ _) hq
  obtain ⟨α',β',J',ha',hb',hf⟩ := Cover.face_coordinates h
  obtain ⟨U,V,T,W,h'⟩ := hE.join hl (by omega) t.vp' h₁ h₂ hz hq
    (IntegralAxis.grid_mod t.first.bound huq α)
    (inner t.first.bound h.leading_left.bound hu hd hα ha')
    (inner t.second.bound h.leading_right.bound hu hd hβ hb') hf
  exact ⟨U,V,J',T,W,h'⟩

theorem branch_box {A : ℕ} (h : Branch P Q H z g r s M B w 1 d e k)
    (t : PositiveSide P Q Z r s g A b M B u v l D c)
    (hz' : ∃ x, (v*d).Coprime ((col H).rootMultiplicity x))
    (hu : u = v*w+a) (hd : D = v*d+a*B)
    (hn : (r+s)*D-c+a = (r+s)*(a*B)+((r+s)*d-e)*v)
    (hr : D*(((r+s)*d-e)*v) < ((r+s)*D-c)*(v*d))
    (hi : i*(v*d) = D*(((r+s)*d-e)*v))
    (hb : D = b*a) (hc : a < c) (he : D+v*g = b*(u+v))
    (hq : v ∣ a+q)
    (step : ∀ j : ℕ, (↑(r*D:ℕ):ℤ) ∣ (↑(s*D:ℕ):ℤ)*j →
      (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*j → (↑(r*D:ℕ):ℤ) ∣ (i:ℤ)*j → r*b ∣ j) :
    ∃ U V J, Face r s d e B U V (GD.unitLeading (col H)) J ∧
      Bound (axis 0) U ↑(r*d:ℕ) ∧ Bound (axis 0) V ↑(s*d:ℕ) := by
  obtain ⟨U,V,J,T,W,h,h₁⟩ := branch_join h t hz' hu hd hn hr hi hb hc he hq step
  have he (m : ℕ) : a*(m*b) = a*(m*B)+v*(m*d) := by
    calc
      _ = m*D := by rw [hb]; ring
      _ = _ := by rw [hd]; ring
  exact ⟨U,V,J,h,h₁.first.axis_bound t.vp' (he r) h₁.left,h₁.second.axis_bound t.vp' (he s) h₁.right⟩

end J2.CommonRow
