module

public import J2.TwentyFour396.Heavy
import J2.Residue.Regular

/-! # The first two coefficients of the path at the simple site -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] {P Q U V : Plane K} {f : Polynomial K}
    {a w z J α : K} {r s c k : ℕ}

abbrev light := inward 8 3

def walk (c A B : K) := y K+C c+C A*x K+C B*x K^2

def move (c A B : K) := subst (x K) (walk c A B)

private theorem path_poly (path : Shifts r s c k (center z P) (center z Q) U V) :
    ∃ p : Polynomial K, p.eval 0 = z ∧ U = subst (x K) (y K+along p) P := by
  induction path with
  | refl => exact ⟨Polynomial.C z,by simp,by simp [center]⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨p,hp,rfl⟩ := ih
    refine ⟨Polynomial.C w*Polynomial.X^i+p,by simp [t.ap.ne',hp],?_⟩
    simp [subst_subst,subst_along,shiftY,add_assoc]

open Polynomial in
private theorem truncate {p : K[X]} (hp : p.eval 0 = z)
    (hu : Bound light (subst (x K) (y K+along p) P) (-24)) :
    Bound light (move z (p.coeff 1) (p.coeff 2) P) (-24) := by
  let q := Polynomial.C z+Polynomial.C (p.coeff 1)*Polynomial.X+
    Polynomial.C (p.coeff 2)*Polynomial.X^2
  have hd : Polynomial.X^3 ∣ q-p := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;> simp [q,coeff_zero_eq_eval_zero,hp,Polynomial.coeff_X_pow]
  obtain ⟨W,hw⟩ : x K^3 ∣ along (q-p) := by simpa using map_dvd along hd
  have ht : Bound light (along (q-p)) (-8) := by
    rw [hw]
    exact (((bound_x K light).pow 3).mul (nonpos W 8 3)).mono (by decide)
  have hv := Bound.subst hu (bound_x K light) ((bound_y K light).add ht)
  rw [subst_subst,subst_x,map_add,subst_y,subst_along,map_sub,add_assoc,sub_add_cancel] at hv
  simpa only [move,walk,q,map_add,map_mul,map_pow,along_X,along_C,add_assoc] using hv

theorem face_light [CharZero K] [IsAlgClosed K] (g : Face 3 4 3 5 24 P Q f J)
    (ho : f.rootMultiplicity z = 1) :
    ∃ u v, Bound light (move z u v P) (-24) := by
  have h := g.chart ho (by decide)
  obtain ⟨_,_,path,_,t⟩ := h.forced (a := 8) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨p,hp,rfl⟩ := path_poly path
  exact ⟨_,_,truncate hp t.first⟩

theorem Span.simple [CharZero K] (g : Span P 3) (ha : a ≠ 0)
    (hz : z ≠ 0) (hz3 : z^3 = a*w) {u v : K}
    (hp : Bound light (move z u v (lifted α 3 P)) (-24)) (h D : K) :
    ∃ A B, Bound light (move (w-1) A B (panel a h D (normal α a w 3) 3 P)) (-24) := by
  let R := y K+C v*x K^2
  let S := C u*x K+R
  let Z := walk z u v
  let T := x K*Z
  let A := h+a⁻¹*(3*z*u)
  let B := D+a⁻¹*(3*v)
  let V := undo a h D T Z-C (w-1)-C A*T-C B*T^2
  have he : Z = C z+S := by unfold Z walk S R; ring
  have hx : Bound light (x K) (-3) := bound_x _ _
  have hy : Bound light (y K) (-8) := bound_y _ _
  have hr : Bound light R (-6) := (hy.mono (by decide)).add ((hx.pow 2).C_mul _)
  have hs : Bound light S (-3) := (hx.C_mul _).add (hr.mono (by decide))
  have ht : Bound light Z 0 := he.symm ▸ (bound_C _ _).add (hs.mono (by decide))
  refine ⟨A,B,g.down ha hz ht ?_ (V := V) ?_
    (show a⁻¹*3*z^2 ≠ 0 from mul_ne_zero (mul_ne_zero
      (inv_ne_zero ha) (by norm_num)) (pow_ne_zero _ hz)) hp w h D _ ?_⟩
  · rw [show x K*Z-C z*x K = x K*S by rw [he]; ring]
    exact (hx.mul hs).mono (by decide)
  · have hc : (C a⁻¹ : Plane K)*C z^3 = C w := by
      rw [← map_pow,← map_mul,hz3,inv_mul_cancel_left₀ ha]
    rw [show V-C (a⁻¹*3*z^2)*y K = C a⁻¹*(S^3+C (3*z)*S*R-
        C (3*v)*x K^2*(C (2*z)*S+S^2)) by
      simp only [V,undo,T,A,B,he,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,S,R]
      linear_combination hc]
    exact (((hs.pow 3).add ((hs.C_mul _).mul hr)).sub (((hx.pow 2).C_mul _).mul
      ((hs.C_mul _).add ((hs.pow 2).mono (by decide))))).C_mul _
  · rw [move,subst_subst,subst_x]
    simp only [walk,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,V,T]
    rw [show undo a h D (x K*Z) Z-C (w-1)-C A*(x K*Z)-C B*(x K*Z)^2+C (w-1)+
      C A*(x K*Z)+C B*(x K*Z)^2 = undo a h D (x K*Z) Z by ring]

theorem Span.zero_site (g : Span P 3) (a h D μ : K) :
    Bound light (move (-1) h D (panel a h D μ 3 P)) (-24) := by
  have hu : Bound light (raw 3 P) (-24) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    have hh := g.bound _ hm
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hh),wt_dir]
    rw [wt_dir] at hh
    omega
  have he : move (-1) h D (adjust a h D) = C a*y K := by
    simp only [move,adjust,walk,map_mul,map_add,map_sub,map_pow,map_one,subst_C,subst_x,
      subst_y,map_neg]
    ring
  rw [panel,map_mul,move,subst_C,subst_subst,subst_x]
  rw [move] at he
  rw [he]
  exact (hu.subst (bound_x K light) ((bound_y K light).C_mul _)).C_mul _

theorem prepared_light [CharZero K] [IsAlgClosed K] {L : Polynomial K}
    (g : Face 3 4 3 5 24 (lifted α 3 P) Q f J)
    (o : Orbits f L 3 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hr : L.rootMultiplicity (a*w) = 1) (hp : Span P 3) (h D : K) :
    ∃ A B, Bound light (move (w-1) A B (panel a h D (normal α a w 3) 3 P)) (-24) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a*w) (by decide : 0 < 3)
  have hn : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha hw (by simpa using hz.symm)
  obtain ⟨u,v,hu⟩ := face_light g (show f.rootMultiplicity z = 1 by rw [o.order hn,hz,hr])
  exact hp.simple ha hn hz hu h D

end J2.TwentyFour396
