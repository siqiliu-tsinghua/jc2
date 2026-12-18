module

public import J2.Nine375.Double
public import J2.Cluster.Forced
public import J2.Residue.Descend
public import J2.Residue.SelectRational

/-! # Recovering the terminal exponent gaps on a ramified chart -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

variable {A B m k d r s n l : ℕ} {e τ : ℤ}

omit [CharZero K] [IsAlgClosed K] in
theorem focus_grid (h : Bound (inward r s) P (-((r:ℤ)*m))) (a : K) :
    Grid (center 0 (MvPolynomial.C a*focus r s m P)) r s (-((r:ℤ)*m)) := by
  have g : Grid (focus r s m P) r s (-((r:ℤ)*m)) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one P).zero_child h
  simpa [center] using (grid_C a r s).mul g

omit [CharZero K] [IsAlgClosed K] in
theorem sparse (hg : Grid P A B e) (hp : Bound (inward r s) P (-((r:ℤ)*m)))
    (hc : r.Coprime s) (hs : 0 < s) (hm : 0 < m)
    (hd : (initialCol P r s m).natDegree = m)
    (hs' : ∀ q : ℕ, B ∣ (r+s*A)*q → d ∣ s*q)
    (i : ℕ) (hi : i ≤ m) (hn : ¬ d ∣ m-i) :
    (initialCol P r s m).coeff i = 0 := by
  have ht : (initialCol P r s m).coeff m ≠ 0 := by
    conv_lhs => arg 2; rw [← hd]
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hd; omega)
  by_contra hh
  have hlt : i < m := hi.lt_of_ne (by rintro rfl; simp at hn)
  rw [initialCol,hp.border_reindex] at hh ht
  obtain ⟨q,_,he,hq⟩ := hg.gap (k := m) hc hs hh ht hlt
  exact hn (by rw [he]; exact hs' q hq)

omit [CharZero K] [IsAlgClosed K] in
theorem sharpen (t : Tie P Q 4 5 k r s)
    (hp : Grid P A B e) (hq : Grid Q A B τ) (hk : 0 < k)
    (hs : ∀ q : ℕ, B ∣ (r+s*A)*q → d ∣ s*q)
    (h : EndForm 4 5 k s (initialCol P r s (4*k)) (initialCol Q r s (5*k)) z J) :
    EndForm 4 5 k d (initialCol P r s (4*k)) (initialCol Q r s (5*k)) z J :=
  ⟨h.da,h.db,h.leadA,h.leadB,
    sparse hp t.first t.coprime t.bp (by omega) h.da hs,
    sparse hq t.second t.coprime t.bp (by omega) h.db hs,h.eqn⟩

omit [IsAlgClosed K] in
theorem light (ho : Orbits f L n l) (hl : Opposite.masses L = [1])
    (z : K) (hz : z ≠ 0) : f.rootMultiplicity z ≤ 1 := by
  rw [ho.order hz]
  by_contra! hh
  have hw := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr
    (show 0 < L.rootMultiplicity (z^n) by omega),rfl⟩
  simp [hl] at hw
  omega

end J2.Nine375
