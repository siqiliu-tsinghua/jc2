module

public import J2.GD.Light

/-! # Common translations at a light root with negative area exponent -/

@[expose] public section
noncomputable section
namespace J2.GD
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K}

/-- Test possible root multiplicities at a proper split for negative
area exponent -c, cutting the search off at height L/k. -/
def negativeTest (E c k L : ℕ) : Bool :=
  (List.range (k+1)).any fun b =>
    (List.range (b*L/k+1)).any fun a =>
      decide (0 < b ∧ 0 < a ∧ a*k < b*L ∧ Nat.Coprime a b) &&
      (List.range k).any fun n =>
        decide (0 < n ∧ (b*n ≤ k ∨ n ≡ k [MOD b]) ∧ b*E-a*k ∣ (a+b*c)*n)

variable {E F c k a b n L : ℕ}

theorem negative_hit (hb : 0 < b) (ha : 0 < a) (hl : a*k < b*L)
    (hco : Nat.Coprime a b) (hw : b ≤ k)
    (hn : 0 < n) (hn' : n < k) (ho : b*n ≤ k ∨ n ≡ k [MOD b])
    (hd : b*E-a*k ∣ (a+b*c)*n) : negativeTest E c k L = true := by
  have hi := (Nat.le_div_iff_mul_le (hb.trans_le hw)).mpr hl.le
  simp only [negativeTest,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨b,by omega,a,by omega,⟨hb,ha,hl,hco⟩,n,hn',hn,ho,hd⟩

variable [CharZero K] [IsAlgClosed K]

theorem negative_full {W : Plane K} (h : Split P P (front P k a b) 1 1 k a b) (hp : Starts P k)
    (hb : Bound (inward a b) P (-((a:ℤ)*k))) (hk : 0 < k) (ha : 0 < a) (hb' : 0 < b)
    (hco : Nat.Coprime a b) (hl : a*k < b*E)
    (hj : localJac E F P Q = x K^(E+F+c)*W) (hn : (border W).eval 0 ≠ 0)
    (cut : a*k < b*L) (ht : negativeTest E c k L = false) :
    ∃ z : K, (col (front P k a b)).rootMultiplicity z = k := by
  have hA : (b:ℤ)*E + -((a:ℤ)*k) = ↑(b*E-a*k:ℕ) := by
    rw [Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul,sub_eq_add_neg]
  have hL := layer_of_top (hp.top hb) E
  rw [hA] at hL
  have hp' := Nat.cast_pos (α := ℤ) |>.mpr (Nat.sub_pos_of_lt hl)
  have hd := h.degree hb'
  have hd' := hk.trans_eq hd.symm
  have hlayer := unit_layer ha hb' hn hj
  have hq : Q ≠ 0 := by
    intro hh
    have hz := hlayer.top.nonzero
    simp [hh,localJac,J2.radial] at hz
  obtain ⟨B,g,hg⟩ := layer_exists a b F hq
  have he : (E:ℤ)+F-↑(E+F+c:ℕ) = -(c:ℤ) := by omega
  obtain ⟨N,D,hm,_⟩ := eliminate hL hg hlayer (Nat.cast_pos.mpr hb') hp'
    (sub_neg.mpr (show (b:ℤ)*((E:ℤ)+F-↑(E+F+c:ℕ)) < a by
      rw [he,mul_neg]
      exact lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) (by omega)))
    hd' (by simp [RowRel])
  rw [neg_sub,he,mul_neg,sub_neg_eq_add,← Nat.cast_mul,← Nat.cast_add,
    Int.toNat_natCast,Int.toNat_natCast] at hm
  by_contra! hno
  obtain ⟨z,hz,hdv⟩ := hm.integral (by rw [hd]; exact hno)
  have hle' := (order_le_degree _ z).trans_eq hd
  have hh := negative_hit hb' ha cut hco (h.width ha hb' hco) hz
    (lt_of_le_of_ne hle' (hno z)) (h.root_options hco hb' z) hdv
  simp [ht] at hh

/-- In the absence of a possible integral pole, translations suffice
up to the prescribed height L/k. -/
theorem negative_until {W : Plane K} (hp : Starts P k) (hk : 0 < k) (he : 0 < E)
    (hj : localJac E F P Q = x K^(E+F+c)*W) (hn : (border W).eval 0 ≠ 0)
    (hL : L ≤ E) (ht : negativeTest E c k L = false) :
    ∃ U, Shifts 1 1 E k P P U U ∧ Starts U k ∧
       Bound (inward L k) U (-((L:ℤ)*k)) := by
  suffices ∀ {U V T : Plane K} {l : ℕ}, Starts U k → Shifts 1 1 E k P P U U →
      localJac E F U V = x K^(E+F+c)*T → (border T).eval 0 ≠ 0 →
      (∀ a b : ℕ, 0 < a → 0 < b → Wide (front U k a b) → b*l < a) →
      ∃ W, Shifts 1 1 E k P P W W ∧ Starts W k ∧
        Bound (inward L k) W (-((L:ℤ)*k)) from
    this (l := 0) hp .refl hj hn (by simp; intros; assumption)
  intro U V T l hu path hj' hT hv
  induction hd : E-l using Nat.strong_induction_on generalizing U V T l with
  | h n ih =>
    obtain ⟨a,b,ha,hb,hl,hw,hr⟩ := slope hu hk he
    rcases le_or_gt (b*L) (a*k) with hle|cut
    · exact ⟨U,path,hu,weaken hw hb (by rw [mul_comm L,mul_comm k]; exact hle)⟩
    have hlt := cut.trans_le (Nat.mul_le_mul_left b hL)
    obtain ⟨hco,hwide⟩ := hr hlt
    have hs : Split U U (front U k a b) 1 1 k a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨z,hz⟩ := negative_full hs hu hw hk ha hb hco hlt hj' hT cut ht
    have heq := hs.integer hb hco hk hz
    subst b
    rw [one_mul] at hlt
    have ha' := (Nat.le_mul_of_pos_right a hk).trans_lt hlt
    have h₁ := hv a 1 ha hb hwide
    rw [one_mul] at h₁
    have tt : Tie U U 1 1 k a 1 :=
      ⟨ha,hb,hco,by simpa only [one_mul] using hw,by simpa only [one_mul] using hw,
        Or.inl (by simpa only [one_mul] using hwide)⟩
    have hp' := hu.shift (show border (shiftY a z) = Polynomial.X by simp [shiftY,ha.ne'])
    have hh : localJac E F (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V) =
        x K^(E+F+c)*subst (x K) (shiftY a z) T := by
      rw [localJac_subst_y,hj']; simp [shiftY,y]
    refine ih (E-a) (by omega) hp' (path.push tt ha' hs hz) hh (by simpa [border_subst,shiftY,ha.ne'] using hT) (l := a) ?_ rfl
    intro a' b' ha'' hb'' hh'
    obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
    exact hh'.after ha'' hb'' hb₀ (hh₀.symm ▸ hs.translate hz)

end J2.GD
