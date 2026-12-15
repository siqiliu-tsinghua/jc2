module

public import J2.UnitChart.Basic

/-! # The ordinary cut and multiplicity sieve for a unit Jacobian source -/

@[expose] public section
noncomputable section
namespace J2.UnitChart
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V H : Plane K} {r s D c k a b d e l : ℕ}
variable [CharZero K]

theorem resolve (h : UnitChart P Q r s D c k) :
    ∃ U V : Plane K, ∃ a b d e : ℕ,
      Shifts r s c k P Q U V ∧ UnitChart U V r s D c k ∧
      Tie U V r s k a b ∧ Cut r s D c k a b d e ∧
       (e = (r+s)*d ∨ e < (r+s)*d ∧
         ∃ H : Plane K, Split U V H r s k a b ∧ ∀ z : K, (col H).rootMultiplicity z ≠ k) := by
  suffices ∀ {F G : Plane K}, UnitChart F G r s D c k → Shifts r s c k P Q F G →
      ∃ U V : Plane K, ∃ a b d e : ℕ,
        Shifts r s c k P Q U V ∧ UnitChart U V r s D c k ∧
        Tie U V r s k a b ∧ Cut r s D c k a b d e ∧
         (e = (r+s)*d ∨ e < (r+s)*d ∧
           ∃ H : Plane K, Split U V H r s k a b ∧ ∀ z : K, (col H).rootMultiplicity z ≠ k)
    from this h .refl
  clear h
  intro U V h path
  obtain ⟨a,b,t⟩ := h.tie
  induction hn : (if b = 1 then c-a else 0) using Nat.strong_induction_on
      generalizing U V a b with
  | h n ih =>
    obtain ⟨d,e,u⟩ := h.cut t
    rcases u.bound.eq_or_lt with he|hlt
    · exact ⟨_,_,_,_,_,_,path,h,t,u,Or.inl he⟩
    obtain ⟨H,hH⟩ := UnitSource.split (r := r) (s := s) (D := D) (c := c)
      h.source h.rp h.sp h.coprime h.kp h.bound h.first h.second t u hlt
    by_cases hex : ∃ z : K, (col H).rootMultiplicity z = k
    · obtain ⟨z,hz⟩ := hex
      have hb := hH.integer t.bp t.coprime h.kp hz
      subst b
      simp only [ite_true] at hn
      have ha : a < c := by
        have hs := u.source
        have := u.ep
        omega
      have h' := h.move t.ap z
      obtain ⟨a',b',t'⟩ := h'.tie
      have hlt' := hH.after t hz t'
      apply ih (if b' = 1 then c-a' else 0) ?hlt' h' (path.push t ha hH hz) a' b' t' rfl
      split
      · subst b'; simp only [one_mul] at hlt'; omega
      · omega
    · exact ⟨_,_,_,_,_,_,path,h,t,u,Or.inr ⟨hlt,H,hH,not_exists.mp hex⟩⟩

theorem clock (h : UnitChart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hH : Split P Q H r s k a b) :
    ∃ S : Polynomial K, Clock e d (col H) S (-(b:K)/r) ∧ 1 ≡ S.natDegree [MOD b] := by
  obtain ⟨α,β,hα,_,hP,hQ⟩ := hH.powers
  have hf := u.layer h.first t.first
  have hg := u.layer h.second t.second
  rw [hP,map_mul,map_pow,col_C] at hf
  obtain ⟨J,hj⟩ := h.layer t.ap t.bp
  have hrel : RowRel (↑(r*d : ℕ)) (b*(c:ℤ)-a-e) (Polynomial.C α*(col H)^r) (Polynomial.C J) := by
    rw [← u.source_int,sub_self]
    exact rowRel_C _ _ _
  have hdeg : 0 < (Polynomial.C α * (col H)^r).natDegree := by
    rw [natDegree_C_mul hα,natDegree_pow,hH.degree t.bp]
    exact Nat.mul_pos h.rp h.kp
  obtain ⟨S,hclock,hdiv⟩ := local_eliminate hf hg hj (Nat.cast_pos.mpr t.bp)
    (Nat.cast_pos.mpr (Nat.mul_pos h.rp u.dp)) (Nat.cast_pos.mpr u.ep) hdeg hrel
  rw [Int.toNat_natCast,Int.toNat_natCast,Int.cast_natCast] at hclock
  refine ⟨S,hclock.of_power h.rp u.dp (hH.col_ne t.bp) hα,?_⟩
  apply Nat.ModEq.cancel_left_of_coprime t.coprime.symm.gcd_eq_one
  rw [Nat.modEq_iff_dvd,mul_one,Nat.cast_mul]
  rwa [mul_sub,mul_one] at hdiv

theorem child (h : UnitChart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hH : Split P Q H r s k a b)
    (z : K) (hz : (col H).rootMultiplicity z = l) (hl : d < e*l) :
    UnitChart (centerFace (inward a b) (-((a:ℤ)*(r*k : ℕ))) 1 z P)
      (centerFace (inward a b) (-((a:ℤ)*(s*k : ℕ))) 1 z Q) r s d e l := by
  obtain ⟨α,β,hα,hβ,hP,hQ⟩ := hH.powers
  have hn := hH.col_ne t.bp
  refine ⟨h.left,h.right,h.coprime,u.dp,hl,u.bound,
    starts_reindex t.first hα hP hn hz,starts_reindex t.second hβ hQ hn hz,?_⟩
  obtain ⟨J,hJ,hj⟩ := h.source.next h.bound t u
  obtain ⟨W,hw,hb⟩ := hj.eq
  refine ⟨center z W,?_,?_⟩
  · change localJac _ _ (center z (focus a b (r*k) P)) (center z (focus a b (s*k) Q)) = _
    rw [center,localJac_subst_y,hw,map_mul,map_pow,subst_x,
      show MvPolynomial.pderiv 1 (y K+MvPolynomial.C z) = 1 by simp [y],mul_one]
  rw [border_center,hb,eval_comp,eval_C]
  exact hJ

variable [IsAlgClosed K] {fuel : ℕ}

theorem descend (h : UnitChart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d)
    (hH : Split P Q H r s k a b) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) :
    ∃ (z : K) (l : ℕ), ChildStep r s D c k a b d e l ∧ (col H).rootMultiplicity z = l ∧
      UnitChart (centerFace (inward a b) (-((a:ℤ)*(r*k : ℕ))) 1 z P)
        (centerFace (inward a b) (-((a:ℤ)*(s*k : ℕ))) 1 z Q) r s d e l := by
  obtain ⟨S,hc,hmod⟩ := h.clock t u hH
  have hf := hH.degree t.bp
  have hpos : 0 < (col H).natDegree := hf.symm ▸ h.kp
  have hS : 1 < S.natDegree := by
    by_contra! hle
    obtain ⟨z,hz⟩ := hc.linear_root hpos hle
    exact hm z (hz.trans hf)
  have hnd : ¬d ∣ e := by
    intro hd
    obtain ⟨z,hz⟩ := hc.one_root_of_dvd hpos hd
    exact hm z (hz.trans hf)
  have hdeg := hc.degree hpos hS
  rw [hf] at hdeg
  have hd := u.dvd_excess hdeg hS hmod
  obtain ⟨z,hz⟩ := hc.heavy (by rw [hf]; exact u.excess h.heavy)
  have hl := lt_of_le_of_ne ((order_le_degree (col H) z).trans_eq hf) (hm z)
  exact ⟨z,_,⟨u,hlt,hH.width t.ap t.bp t.coprime,hd,hnd,hH.root_options t.coprime t.bp z,hl,hz⟩,rfl,h.child t u hH z rfl hz⟩

theorem step (h : UnitChart P Q r s D c k) :
    (∃ a b d e, Cut r s D c k a b d e ∧ e = (r+s)*d ∧ (b ∣ r ∨ b ∣ s)) ∨
    (∃ a b d e l, ChildStep r s D c k a b d e l ∧ ∃ U V : Plane K, UnitChart U V r s d e l) := by
  obtain ⟨U,V,a,b,d,e,_,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact Or.inl ⟨a,b,d,e,u,he,h'.critical t u he⟩
  · obtain ⟨z,l,w,_,h₁⟩ := h'.descend t u hlt hH hm
    exact Or.inr ⟨a,b,d,e,l,w,_,_,h₁⟩

theorem survives (h : UnitChart P Q r s D c k) (hf : k ≤ fuel) :
    Sieve.survives r s fuel D c k = true := by
  induction fuel generalizing P Q D c k with
  | zero => have := h.kp; omega
  | succ fuel ih =>
    rw [Sieve.survives,Bool.or_eq_true]
    rcases h.step with ⟨a,b,d,e,u,he,hb⟩|⟨a,b,d,e,l,u,U,V,h'⟩
    · exact Or.inl (u.terminal he hb h.bound (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp))
    · exact Or.inr (u.accept (ih h' (Nat.le_of_lt_succ (u.smaller.trans_le hf))))

end J2.UnitChart
