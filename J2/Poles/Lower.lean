module

public import J2.Poles.Descent

/-! # Descending through the diagonal, retaining arbitrary shear-stable data -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles.Diagonal

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P : Plane K}
  {m E γ l : ℕ} {w : Weight}

theorem pure (h : Diagonal P m E γ) (hx : 0 < w 0) (hw : w 0 < 2*w 1)
    (hne : w 0 ≠ w 1) (hu : w 1 ≤ γ*w 0) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have he := h.ep
  have hm := h.triple
  have hy : 0 < w 1 := by omega
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hd := hp.faceCol_degree h.vertex hx hy
  obtain ⟨z,k,hk,hz,hl,_⟩ := h.witness hx (by omega) hu hp
  have hh : k = m := by
    rw [hm,Nat.cast_mul,Nat.cast_ofNat] at hl
    rcases hk with hk|hk|hk <;> rw [hk] at hl hz ⊢
    · exfalso
      apply (not_le_of_gt _ hl)
      linear_combination (E:ℤ)*hw
    · rw [Nat.cast_mul,Nat.cast_ofNat] at hl
      have ht' : w 1 < w 0 := lt_of_le_of_ne (by
        apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr he : 0 < (E:ℤ))
        linear_combination hl) hne.symm
      exfalso
      have hg := faceCol_gaps hy ht' (m*w 1) P
      by_cases h₀ : z = 0
      · subst z
        obtain ⟨v,_,hv,hv'⟩ := hg.order_at_zero (ht.faceCol_ne hx.ne') (by omega)
        have ha : w 0*E < m*w 1 := by
          rw [hm,Nat.cast_mul,Nat.cast_ofNat]
          linear_combination (E:ℤ)*(by omega : w 0 < 3*w 1)
        have := Nat.le_of_dvd hv (h.orders hy hx.ne' ha ht v)
        omega
      · have := hg.order_bound h₀
        omega
  exact ⟨z,full_multiplicity (ht.faceCol_ne hx.ne') hd (hz.trans hh)⟩

theorem half (h : Diagonal P m E γ) (hp : Level (dir 1 1) P m)
    (hm : MonoRow (dir 1 1) P m) : Level (dir 2 1) P m := by
  have hh := (hm.top (dir 2 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 1 1) (dir 2 1) u t
  have hx : v 0 = u+2*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑m*dir 1 1 1)+t*(↑m*dir 2 1 1) =
      ↑m*v 1 by rw [hy]; simp; ring] at hb hd
  have hγ := h.test.scale
  have hv : v 1 ≤ γ*v 0 :=
    (show v 1 ≤ v 0 by omega).trans (le_mul_of_one_le_left (by omega) (by omega))
  obtain ⟨z,hpure⟩ := h.pure (w := v) (by omega) (by omega) (by omega) hv hb
  have hn' : ¬ v 0 ∣ v 1 := fun hdiv => by
    have := Int.le_of_dvd (show 0 < v 1 by omega) hdiv
    omega
  have hc : PureCorner v P 0 m z := by simpa [PureCorner,PureRow,wt_idx] using hpure
  have hpos : 0 < m := by have := h.triple; have := h.ep; omega
  have hm' : MonoRow v P m := by
    simpa [MonoCorner,MonoRow,wt_idx] using hc.trivial hpos hn' (by omega)
  rw [hm'.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem lower (A : Plane K → Prop)
    (data : ∀ ⦃U⦄, A U → Diagonal U m E γ)
    (step : ∀ ⦃U l⦄ (z : K), A U → 0 < l → l ≤ γ → A (subst (x K) (shiftY l z) U))
    (base : A P) (hl : 1 ≤ l) (hu : l ≤ γ) (hp : Level (dir 1 l) P m) :
    ∃ U, A U ∧ Bound (axis 0) U E := by
  have hm := (data base).triple
  have he := (data base).ep
  exact OuterWitness.descend (by omega : E < m) (by rw [hm]; exact dvd_mul_left _ _)
    A (fun _ h => (data h).test) step (fun _ h hp hm' => (data h).cap ((data h).half hp hm'))
    base hl hu hp

end J2.Poles.Diagonal
