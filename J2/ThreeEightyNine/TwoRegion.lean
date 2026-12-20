module

public import J2.ThreeEightyNine.TwoOrbit
public import J2.Transfer.Paired
public import J2.Seventeen.Outside.Depths

/-! # Divisibility in every translated chart above the two-point orbit -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

structure Region (P : Plane K) (k : ℕ) : Prop where
  start : Starts P k
  positive : 0 < k
  source : ∃ (U : Plane K) (D : K), D ≠ 0 ∧ localJac 54 81 P U = MvPolynomial.C D*x K^138
  orders : ∀ {i j : ℕ}, 0 < i → 0 < j → i*k < j*54 →
    Bound (inward i j) P (-((i:ℤ)*k)) →
    ∀ w : K, 6 ∣ (col (front P k i j)).rootMultiplicity w

namespace Twin

omit [CharZero K] [IsAlgClosed K] in
theorem tall (g : Twin P Q R T f J A n) : Tall P 6 2 (f^2) := by
  have hn := pow_ne_zero 2 g.monic.ne_zero
  refine ⟨by decide,by decide,layer_border g.first hn _,?_,?_⟩
  · apply not_full_of_order hn (z := 0)
    · rw [order_pow g.monic.ne_zero,g.base]; decide
    · rw [order_pow g.monic.ne_zero,g.base,natDegree_pow,g.degree]; decide
  · rw [natDegree_pow,g.degree]; decide

theorem jac (g : Twin P Q R T f J A n) :
    localJac 54 81 (left2 P) (reindex (dir (↑(2:ℕ)) 1) 99 1 Q) =
      MvPolynomial.C (-2*J)*x K^138 := by
  have hp : Bound (dir (↑(2:ℕ)) 1) P 66 := g.split.level
  have ht := top_of_mem hp g.toBoard.orders.2.vertex (by simp [wt_idx])
  have hq : Bound (dir (↑(2:ℕ)) 1) Q 99 := by
    have hn : Q ≠ 0 := by
      intro he
      have h := g.second
      rw [he,map_zero] at h
      exact pow_ne_zero 3 g.monic.ne_zero h.symm
    obtain ⟨D,hd⟩ := top_exists (dir (↑(2:ℕ)) 1) hn
    have hh := g.toBoard.orders.1 (by decide) (by decide) ht hd
    norm_num at hh
    exact hd.bound.mono (by omega)
  have hw : inward (-1) (-2) = dir (↑(2:ℕ)) 1 := by ext i; fin_cases i <;> simp
  rw [← hw] at hp hq
  have he := inward_source hp hq (E:=6) (F:=9) (n:=13) g.equation
  rw [hw] at he
  norm_num at he
  simpa [left2] using he

theorem region (g : Twin P Q R T f J A n) (V : Plane K) (hv : border V = X+C z)
    (hd : MvPolynomial.pderiv 1 V = 1) (hk : 0 < k)
    (hz : (border (left2 P)).rootMultiplicity z = k) :
    Region (subst (x K) V (left2 P)) k := by
  have h : Bound (dir (↑(2:ℕ)) 1) P 66 := g.split.level
  unfold left2 at hz
  rw [h.border_reindex] at hz
  change (faceCol (dir (↑(2:ℕ)) 1) 66 P).rootMultiplicity z = k at hz
  have ht : Top (dir (↑(2:ℕ)) 1) P 66 :=
    top_of_mem h g.toBoard.orders.2.vertex (by simp [wt_idx])
  let t : Arc K := ⟨2,1,1,V,z,by decide,by decide,by decide,hv,hd⟩
  refine ⟨?_,hk,⟨subst (x K) V (reindex (dir (↑(2:ℕ)) 1) 99 1 Q),
    -2*J,mul_ne_zero (by norm_num) g.jn,?_⟩,?_⟩
  · have hs := t.starts ht
    rw [show (faceCol t.outer 66 P).rootMultiplicity t.z = k from hz] at hs
    exact hs
  · rw [localJac_subst_y,g.jac,hd]
    simp
  intro i j hi hj he hp w
  let v : Arc K := ⟨2,i,j,V,z,by decide,by omega,by omega,hv,hd⟩
  have ha : 0 < v.b*(66-v.s*6)-v.a*k := by
    change 0 < (j:ℤ)*54-i*k
    rw [sub_pos]
    exact_mod_cast he
  have hf := Arc.focus (v:=v) (E:=6) ht (by change 2*6 < (66:ℤ); decide) hk hz hp ha
  have hs := hf.both g.tall (layer_border g.second (g.monic.pow 3).ne_zero 9) g.jn
    (by decide : ((13:ℕ):ℤ) = 6+9-2) g.equation (by decide) (by change (1:ℤ) ≤ 2*2; decide) w
  change (6:ℤ) ∣ 9*((col (front (subst (x K) V (left2 P)) k i j)).rootMultiplicity w:ℤ) ∧
    (6:ℤ) ∣ 2*((col (front (subst (x K) V (left2 P)) k i j)).rootMultiplicity w:ℤ) at hs
  omega

theorem centered (g : Twin P Q R T f J A n) (hk : 0 < k)
    (hz : (border (left2 P)).rootMultiplicity z = k) : Region (center z (left2 P)) k :=
  g.region _ (by simp) (by simp [y]) hk hz

end Twin

omit [CharZero K] [IsAlgClosed K] in
theorem Region.cluster (h : Region P k) : Seventeen.Cluster P 54 3 k := by
  obtain ⟨U,D,hD,hj⟩ := h.source
  exact ⟨h.start,h.positive,⟨U,81,138,D,hD,by decide,hj⟩,
    fun hi hij he => h.orders hi (hi.trans hij) he⟩

end J2.ThreeEightyNine.Eights
