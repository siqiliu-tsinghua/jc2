module

public import J2.SixOrbits.Split
public import J2.Residue.SwitchedDelay
public import J2.Residue.Linear

/-! # The first switched coefficient on the sixfold branch -/

@[expose] public section
noncomputable section
namespace J2.SixOrbits
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}

theorem delay (h : Chart P Q 3 4 15 4 6)
    (hv : Value Q (G*P^2) 24 256 i v) (hi : i ≤ 33)
    (hz : i = 33 → (border G).eval 0 = 0) : v = 0 := by
  obtain ⟨U,V,H,path,g⟩ := opening h
  obtain ⟨W,hw,ht⟩ := path.switched_weight hv (by decide)
  let l := if i = 33 then 1 else 0
  have hd : x K^l ∣ zoom 7 3 W := by
    unfold l
    split_ifs with e
    · exact zoom_at_zero (by rw [hw,hz e]) (by decide) (by decide)
    simp
  have hl : l ≤ 1 := by unfold l; split <;> decide
  by_contra hn
  obtain ⟨j,L,hj,hv'⟩ := ht.power_child hn (by decide) g.tie.ap g.tie.bp g.tie.first
    g.tie.second hd (M := 128) (by omega)
  have h₁ : j < 8 := by unfold l at hj; split at hj <;> omega
  apply hn
  apply g.base.switched_split g.tie g.cut g.split hv' (by omega)
  intro z m hm he
  have : m = 1 := by have := g.simple z; omega
  rw [this]
  exact ⟨by decide,8,3,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem plain (h : Chart P Q 3 4 15 4 6) (hv : Value Q (P^2) 24 256 i v) :
    (i < 33 → v = 0) ∧ (i = 33 → v ≠ 0) := by
  constructor
  · intro hi
    exact delay h (G := 1) (by simpa using hv) hi.le (by omega)
  rintro rfl rfl
  obtain ⟨U,V,H,path,g⟩ := opening h
  exact g.nonzero (hv.power_path (by decide) path)

theorem weighted (h : Chart P Q 3 4 15 4 6) (hv : Value Q (P^2) 24 256 33 v)
    (hw : Value Q (G*P^2) 24 256 33 w) :
    w = (border G).eval 0 * v := by
  let c := (border G).eval 0
  have hd : Value Q ((G-MvPolynomial.C c)*P^2) 24 256 33 (w+(-c)*v) := by
    rw [sub_mul,sub_eq_add_neg]
    simpa using hw.add (hv.pad (-c) 0)
  have hh := delay h hd le_rfl (by intro _; simp [c])
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh)

end J2.SixOrbits
