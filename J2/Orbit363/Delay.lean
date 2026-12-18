module

public import J2.Orbit363.Inner

/-! # Width at a child of the first reverse split -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable [CharZero K] [IsAlgClosed K]

theorem early (hs : Starts P r) (hr : 0 < r) (hv : confined P r)
    (hg : Grid P j k L) (he : n*r = 88)
    (hh : ¬Bound (inward n 1) P (-((n:ℤ)*r))) :
    ∃ p q i : ℕ, ∃ z : K, 0 < p ∧ 0 < q ∧ 0 < i ∧ p*r < q*88 ∧
      q*i*22 ≤ r ∧ k ∣ (p+q*j)*i ∧
      Bound (inward p q) P (-((p:ℤ)*r)) ∧
      Split P P (front P r p q) 1 1 r p q ∧
      22 ≤ (col (front P r p q)).rootMultiplicity z := by
  obtain ⟨p,q,hp,hq,hh',hw,ht⟩ := slope hs hr (by decide : 0 < 88)
  have hlt : p*r < q*88 := by
    apply lt_of_le_of_ne hh'
    intro hp'
    apply hh
    apply weaken hw hq
    rw [Nat.one_mul]
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [mul_right_comm,he,hp',mul_comm]
  obtain ⟨hco,hwide⟩ := ht hlt
  let H := front P r p q
  have hd : Split P P H 1 1 r p q := by
    refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height hp q,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp [H]
  have hz0 : (col H).rootMultiplicity 0 < (col H).natDegree := by
    rw [hd.degree hq]
    exact lt_of_le_of_ne ((order_le_degree _ _).trans_eq (hd.degree hq))
      (fun hh => hd.nonzero_center hq hh rfl)
  have gg : Gaps 1 (col H) := fun _ _ _ _ h => h
  obtain ⟨z,hz,hp',_⟩ := gg.order_at_zero (hd.col_ne hq) hz0
  have ht := Nat.le_of_dvd hp' (hv hp hq hlt hw z)
  obtain ⟨i,hi,hb,hdiv⟩ := hg.order_bound hd hco hq (by decide) hz hp'
  exact ⟨_,_,_,_,hp,hq,hi,hlt,(Nat.mul_le_mul_left _ ht).trans hb,hdiv,hw,hd,ht⟩

theorem bound44 (hs : Starts P 44) (hv : confined P 44) (hg : Grid P 2 4 L) :
    Bound (inward 2 1) P (-88) := by
  by_contra hn
  obtain ⟨p,q,i,_,hp,hq,hi,hl,ht,hd,_⟩ := early hs (by decide) hv hg (n := 2) rfl hn
  have hq' := Nat.le_mul_of_pos_right q hi
  have hi' := Nat.le_mul_of_pos_left i hq
  have : q ≤ 2 := by omega
  have : i ≤ 2 := by omega
  interval_cases q <;> interval_cases i <;> omega

theorem tip22 (hs : Starts P 22) (hv : confined P 22) (hg : Grid P 0 2 0)
    (hn : ¬Bound (inward 4 1) P (-88)) :
    ∃ z, Bound (inward 2 1) P (-44) ∧ Split P P (front P 22 2 1) 1 1 22 2 1 ∧
      (col (front P 22 2 1)).rootMultiplicity z = 22 := by
  obtain ⟨p,q,i,z,hp,hq,hi,hl,ht,hd,hw,s,hm⟩ := early hs (by decide) hv hg (n := 4) rfl hn
  have hq' := Nat.le_mul_of_pos_right q hi
  have hi' := Nat.le_mul_of_pos_left i hq
  have : q = 1 := by omega
  have : i = 1 := by omega
  subst q i
  have : p = 2 := by omega
  subst p
  exact ⟨z,hw,s,le_antisymm ((order_le_degree _ _).trans_eq (s.degree (by decide))) hm⟩

theorem bound22 (hs : Starts P 22)
    (hv : ∀ z : K, confined (subst (x K) (shiftY 2 z) P) 22) (hg : Grid P 0 2 0) :
    ∃ z : K, Bound (inward 4 1) (subst (x K) (shiftY 2 z) P) (-88) := by
  have h₀ : confined P 22 := by simpa [shiftY] using hv 0
  by_cases hh : Bound (inward 4 1) P (-88)
  · exact ⟨0,by simpa [shiftY]⟩
  obtain ⟨z,hb,s,hm⟩ := tip22 hs h₀ hg hh
  have hh' := (shiftY_front (a := 2) (k := 22) hb z).2
  have hs' : Starts (subst (x K) (shiftY 2 z) P) 22 := by
    constructor
    · rw [border_shear _ (by decide)]; exact hs.ne
    · rw [border_shear _ (by decide)]; exact hs.ord
  refine ⟨z,?_⟩
  by_contra he
  obtain ⟨_,_,h',_⟩ := tip22 hs' (hv z) (hg.shift (by decide) z) he
  exact h'.wide.not_mono (hh'.symm ▸ s.translate hm)

end J2.Orbit363
