module

public import J2.Small360.Light
public import J2.RationalMinors.PowerCrossing

/-! # Strictness for the second principal determinant at an order-five site -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors

theorem irregular (h : Horizontal P Q T 2 3 100 20)
    (ht : (row T).rootMultiplicity t = 5) (ha : a ≠ 0)
    (hy : Bound (axis 1) U (↑(40:ℕ))) (hj : Keller U V)
    (he : U = MvPolynomial.C a*P)
    (hr : Rows U V 40 9 A M) (hd : A*slice U 40 ≠ 0)
    (hn : (principal M 2).det ≠ 0) :
    2*(A*slice U 40).rootMultiplicity t ≤ (principal M 2).det.rootMultiplicity t := by
  by_contra! ho
  obtain ⟨u,v,E,w,hv,he',hE,hp,hc,h₀,hl⟩ := Small360.position h ht ha
  have hh : translateX t U = MvPolynomial.C a*translateX t P := by rw [he,map_mul,translateX,subst_C]
  rw [← hh] at hp hc h₀ hl
  have hr' := hr.translate t
  have hd' : A.comp (X+C t)*slice (translateX t U) 40 ≠ 0 := by
    rw [slice_translateX,← mul_comp]
    exact mt comp_X_add_C_eq_zero_iff.mp hd
  have hs : 40 ∣ 2*(faceCol (dir v u) E (translateX t U)).rootMultiplicity w := by
    refine Small360.finite_share hr' (hy.translateX_y t) ((translateX_keller t).comp hj)
      hp hv he' hc hd' (by decide) ?_ ?_ hE w
    · rw [principal,shifted]
      exact mt comp_X_add_C_eq_zero_iff.mp hn
    rw [principal,shifted,slice_translateX,← mul_comp]
    have hh : (derivative (X+C t)).eval 0 ≠ 0 := by simp
    erw [order_comp hn hh,order_comp hd hh,eval_add,eval_X,eval_C,zero_add]
    omega
  omega

omit [CharZero K] in
theorem strict_order (hf : f ≠ 0) (hg : g ≠ 0) (hp : p ≠ 0)
    (hi : g.natDegree+5*2*2 ≤ 2*f.natDegree) (hk : p.natDegree = 200)
    (hz : 2*f.rootMultiplicity 0 ≤ g.rootMultiplicity 0+18)
    (h₀ : p.rootMultiplicity 0 = 180)
    (ht : p.rootMultiplicity a = 10) (hs : 2*f.rootMultiplicity a ≤ g.rootMultiplicity a)
    (ho : ∀ z : K, z ≠ 0 → 2*f.rootMultiplicity z*40 ≤
      g.rootMultiplicity z*40+2*2*p.rootMultiplicity z) : False := by
  have hn := mul_ne_zero (pow_ne_zero 80 hf) (X_sub_C_ne_zero a)
  have hr := mul_ne_zero (pow_ne_zero 40 hg) (pow_ne_zero 4 hp)
  have hd : f^80*(X-C a) ∣ g^40*p^4 := by
    apply GD.dvd_of_orders hn
    intro z
    rw [rootMultiplicity_mul hn,rootMultiplicity_mul hr,order_pow hf,order_pow hg,order_pow hp,
      rootMultiplicity_X_sub_C]
    split
    · subst z; omega
    by_cases hz' : z = 0
    · subst z; omega
    have := ho z hz'
    omega
  have hv := natDegree_le_of_dvd hd hr
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X_sub_C,hk] at hv
  omega

def Delay (M : ℕ → K[X]) : Prop :=
  X^22 ∣ (principal M 2).det → (principal M 2).det.coeff 22 = 0

theorem strict (h : Horizontal P Q T 2 3 100 20)
    (ht : (row T).rootMultiplicity t = 5) (ha : a ≠ 0)
    (hj : Keller U V) (he : U = MvPolynomial.C a*P)
    (hP : Profile U R 40 180 5 20) (hq : Bound (dir (-1) 5) V 30)
    (tab : Minors.Table R (reindex (dir (-1) 5) 30 1 V) B 40 256 1 M)
    (hb : border B = border R) : Delay M := by
  intro hx
  by_contra hne
  obtain ⟨A,L,ha',hr⟩ := rows (Q := V) hP.height hP.pos hP.ne 9
  have hd := mul_ne_zero ha' hP.ne
  have hu := hP.unit
  rw [hP.coord] at hu tab hb
  have hr' : Rows U V 40 1 A L := fun j hj => hr j (by omega)
  obtain ⟨hn,ho⟩ := hr'.origin hP.height hP.pos hP.side hq hu hd (h := 2) (n := 256)
    (l := 22) (by decide) (by
      intro B' L' u he
      have eq (j : ℕ) (hj : j < 256) := principal_congr tab u (hb.trans he.symm)
        (h := 2) (by decide) hj
      exact ⟨X_pow_dvd_iff.mpr fun j hj =>
        (eq j (by omega)).symm.trans (X_pow_dvd_iff.mp hx j hj), (eq 22 (by decide)).symm.trans_ne hne⟩)
  have hh := hr.infinity hj hP.height hP.pos hd (by decide) hn hP.degree hP.up hP.total (by decide)
  have hz : 2*(A*slice U 40).rootMultiplicity 0 ≤ (principal L 2).det.rootMultiplicity 0+18 := by
    norm_num at ho
    omega
  have hu' : (slice U 40).rootMultiplicity t = 10 := by
    rw [he,slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) h.top_orders.1),
      rootMultiplicity_C,zero_add]
    exact (h.top_orders.2.2 t).trans (by rw [ht])
  exact strict_order hd hn hP.ne hh hP.degree hz hP.zero hu'
    (irregular h ht ha hP.height hj he hr hd hn)
    (fun z hz => hr.finite hj hP.height hd (by decide) hn (hP.light z hz))

end J2.Horiz360
