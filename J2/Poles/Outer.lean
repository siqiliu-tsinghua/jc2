module

public import J2.Poles.Column
public import J2.Local.Sector

/-!
# Removing all slopes strictly above an integral exterior ratio

The exterior degrees are l times the respective vertical degrees.
The transfer divisibilities force every upper face to be a full power.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {m n l c a b k j : ℕ}
  {f g : Polynomial K} {J : K} {w : Weight}

theorem Guides.bound_at (h : Guides P (↑(m*l:ℕ)) Q (↑(n*l:ℕ)) (↑(n*l:ℕ)))
    (hm : 0 < m) (hl : 0 < l) (hx : idx 0 m ∈ P.support)
    (hn : Q ≠ 0) (hp : Level (dir 1 l) P m) : Level (dir 1 l) Q n := by
  let w := dir ((n:ℤ)+1) (l*((n:ℤ)+1)+1)
  have hw : w 0 = n+1 := rfl
  have hv : w 1 = l*((n:ℤ)+1)+1 := rfl
  have hh : Level w P m := by
    intro d hd
    have ht := hp d hd
    rw [wt_dir,dir_one,mul_one] at ht
    have hle : (d 1:ℤ) ≤ m := le_of_mul_le_mul_right (by omega) (Nat.cast_pos.mpr hl : (0:ℤ) < l)
    rw [wt_pair,hw,hv]
    linear_combination ((n:ℤ)+1)*ht + hle
  have ht := top_of_mem hh hx (by simp [wt_idx])
  obtain ⟨t,hb⟩ := top_exists w hn
  have he := h (by rw [hv]; positivity : 0 < w 1)
    (by rw [hw,hv,Nat.cast_mul]; nlinarith : w 0*↑(m*l:ℕ) < m*w 1) ht hb
  have h₁ : t = n*w 1 := by
    apply mul_left_cancel₀ (show (↑(m*l:ℕ):ℤ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.mul_pos hm hl).ne')
    push_cast at he ⊢
    linear_combination he
  intro d hd
  have h₂ := hb.bound _ hd
  rw [wt_pair,h₁,hw,hv] at h₂
  rw [wt_dir,dir_one,mul_one]
  by_contra! hgt
  apply lt_irrefl (0:ℤ)
  have h₀ : (0:ℤ) < 1 := by decide
  linear_combination h₂ + ((n:ℤ)+1)*Int.add_one_le_of_lt hgt + Int.natCast_nonneg (d 1) + h₀

namespace Poles

structure Upper (m n l c : ℕ) (P Q : Plane K) (f g : Polynomial K) (J : K) : Prop where
  first : border P = f
  second : border Q = g
  fn : f ≠ 0
  gn : g ≠ 0
  mp : 0 < m
  lp : 0 < l
  degree : f.natDegree = m
  mixed : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree
  high : l < c
  limit : c ≤ (m+n)*l
  step : ∀ u : ℕ, (↑(m*l:ℕ):ℤ) ∣ (↑(n*l:ℕ):ℤ)*u → (↑(m*l:ℕ):ℤ) ∣ (c:ℤ)*u → m ∣ u
  jn : J ≠ 0
  equation : localJac (↑(m*l:ℕ)) (↑(n*l:ℕ)) P Q = C J*x K^((m+n)*l-c)

namespace Upper
variable (h : Upper m n l c P Q f g J)
include h

theorem vertex : idx 0 m ∈ P.support := by
  apply mem_support_iff.mpr
  rw [← border_coeff,h.first,← h.degree,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h.fn

theorem tall : Tall P (↑(m*l:ℕ)) c f :=
  ⟨Nat.cast_pos.mpr (Nat.mul_pos h.mp h.lp),Nat.cast_pos.mpr (h.lp.trans h.high),
    layer_border h.first h.fn _,h.mixed,by
      rw [h.degree,← Nat.cast_mul,mul_comm c]
      exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left h.high h.mp)⟩

theorem shift (hk : 0 < k) (z : K) :
    Upper m n l c (subst (x K) (shiftY k z) P) (subst (x K) (shiftY k z) Q) f g J := by
  refine ⟨?_,?_,h.fn,h.gn,h.mp,h.lp,h.degree,h.mixed,h.high,h.limit,h.step,h.jn,?_⟩
  · rw [border_subst,h.first]; simp [shiftY,hk.ne']
  · rw [border_subst,h.second]; simp [shiftY,hk.ne']
  · rw [localJac_subst_y,h.equation]
    simp [shiftY,x,y]

variable [CharZero K] [IsAlgClosed K]

theorem outer :
    Guides P (↑(m*l:ℕ)) Q (↑(n*l:ℕ)) (↑(n*l:ℕ)) ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*(↑(m*l:ℕ):ℤ) < A → Top w P A →
      ∀ z : K, m ∣ (faceCol w A P).rootMultiplicity z := by
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second h.gn _)
    h.jn (by rw [Nat.cast_sub h.limit,add_mul,Nat.cast_add]) h.equation
  refine ⟨hg,?_⟩
  intro w A hw hx ha hp z
  exact h.step _ (ht hw hx ha hp z).1 (ht hw hx ha hp z).2

theorem pure (hw : 0 < w 0) (ha : l*w 0 < w 1)
    (hp : Level w P m) : ∃ z : K, PureRow w P m z := by
  have hy := (mul_pos (Nat.cast_pos.mpr h.lp) hw).trans ha
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hw.ne'
  have hd := hp.faceCol_degree h.vertex hw hy
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by
    rw [Polynomial.degree_eq_natDegree hn,hd]; simp [h.mp.ne'])
  have hh := h.outer.2 hy hw.ne' (by
    rw [Nat.cast_mul,mul_comm (w 0),mul_assoc]
    exact mul_lt_mul_of_pos_left ha (Nat.cast_pos.mpr h.mp)) ht z
  have ht' := Nat.le_of_dvd ((Polynomial.rootMultiplicity_pos hn).mpr hz) hh
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) ht')⟩

/-- Keep any property preserved by the successive polynomial translations. -/
theorem lower_preserving (A : Plane K → Plane K → Prop)
    (next : ∀ {F G : Plane K} {i : ℕ} (z : K), l < i → A F G →
      A (subst (x K) (shiftY i z) F) (subst (x K) (shiftY i z) G))
    (initial : A P Q) (hk : l ≤ k) (hp : Level (dir 1 k) P m)
    (hw : ∀ i : ℕ, l < i → i*w 0 ≤ w 1)
    {d e : ℤ} (hu : Bound w P d) (hv : Bound w Q e) :
    ∃ U V, A U V ∧ Upper m n l c U V f g J ∧ Bound w U d ∧ Bound w V e ∧
      Level (dir 1 l) U m ∧ Level (dir 1 l) V n := by
  induction k,hk using Nat.le_induction generalizing P Q with
  | base =>
    exact ⟨P,Q,initial,h,hu,hv,hp,h.outer.1.bound_at h.mp h.lp h.vertex
      (fun hz => h.gn (by rw [← h.second,hz,map_zero])) hp⟩
  | succ r hr ih =>
    have ht : l < r+1 := by omega
    obtain ⟨z,hz⟩ := h.pure (by simp) (by rw [dir_zero,dir_one,mul_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have hh := h.shift (by omega : 0 < r+1) z
    have hs := bound_shiftY (hw _ ht) z
    refine ih hh (next z ht initial) (advance hb hm h.mp (by simp) rfl (by simp) ?_)
      (hu.subst (bound_x _ _) hs) (hv.subst (bound_x _ _) hs)
    intro u t h₁ h₂ h₃
    apply hh.pure _ _ h₃
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hle : (l:ℤ) ≤ r := by omega
      nlinarith

theorem lower (hk : l ≤ k) (hp : Level (dir 1 k) P m)
    (hw : ∀ i : ℕ, l < i → i*w 0 ≤ w 1)
    {d e : ℤ} (hu : Bound w P d) (hv : Bound w Q e) :
    ∃ U V, Upper m n l c U V f g J ∧ Bound w U d ∧ Bound w V e ∧
      Level (dir 1 l) U m ∧ Level (dir 1 l) V n := by
  obtain ⟨U,V,_,hh⟩ := h.lower_preserving (fun _ _ => True) (by simp) trivial hk hp hw hu hv
  exact ⟨U,V,hh⟩

end Upper
end Poles
end J2
