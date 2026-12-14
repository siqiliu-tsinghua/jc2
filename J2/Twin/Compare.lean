module

public import J2.Twin.Away

/-! # Comparing two weighted residues of the same polynomial fraction -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V T G L W : Plane K} {f g : Polynomial K}
    {α J : K} {a b d e k i j l m n : ℕ}

theorem center_id : center (0:K) = AlgHom.id K (Plane K) := by
  ext i; fin_cases i <;> simp [center]

open Polynomial in
theorem Mothers.split {D c γ N : ℕ} (h : Mothers P Q J D c) (hγ : 0 < γ)
    (hp : Level (dir 1 γ) P 20) (hq : Level (dir 1 γ) Q 30)
    (hg : Bound (dir 1 γ) G (↑(i*γ:ℕ))) (hj : (i+11)*γ < j) (hi : j < N) :
    ∃ v : K, Value (center 0 P) (center 0 (G*Q)) 10 N j v ∧
      Value (center (-1) P) (center (-1) (G*Q)) 10 N j (-v) := by
  have hb : Bound (dir 1 γ) P (↑(20:ℕ)*↑γ) := hp
  have ht : (border P).coeff 20 = 1 := by
    have hd : (border P).natDegree = 20 := by rw [h.first,natDegree_pow,base_degree]
    rw [← hd,h.first]; exact (base_monic.pow _).coeff_natDegree
  have hm : MonicY P 20 :=
    ⟨hb.axis_of_level (by omega),by rw [hb.slice_corner,ht,map_one]⟩
  have hv : Bound (dir 1 γ) (G*Q) (↑(i+30:ℕ)*↑γ) := by
    rw [Nat.cast_add,add_mul,← Nat.cast_mul]
    exact hg.mul hq
  obtain ⟨R,t⟩ := table hm (by decide) hγ hb hv
  have he : entry R j (20-1) = 0 := by
    by_contra hn
    have := t.numerator _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,Nat.cast_add,add_mul,← Nat.cast_mul] at this
    rw [add_mul] at hj
    omega
  have ht := monic_X_sub_C (R := K) (-1)
  have hc := coprime_linear (z := (0:K)) (v := Polynomial.X-Polynomial.C (-1)) (by simp)
  rw [map_zero,sub_zero] at hc
  have ha : border P = Polynomial.X^10*(Polynomial.X-Polynomial.C (-1))^10 := by
    rw [h.first,base_away,mul_pow,← pow_mul,← pow_mul,mul_comm]
  obtain ⟨B,D,S,Z,h₁,h₂,h₃,h₄,h₅⟩ := (t.forward N).split
    (by decide : 0 < 10) (by decide : 0 < 10) (monic_X_pow 10) (natDegree_X_pow _)
    (ht.pow 10) (by simp) ha hc.pow hi
  rw [show entry R j (10+10-1) = 0 from he] at h₅
  refine ⟨_,by rw [center_id]; exact ⟨B,S,h₁,h₃,rfl⟩,_,_,h₂.shift (-1),?_,?_⟩
  · rw [border_center,h₄,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  · rw [shift_entry h₂.low (by decide)]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h₅.symm)

theorem Front.split (h : Front P Q f J) (hp : Level (dir 1 1) P 20)
    (hq : Level (dir 1 1) Q 30) (hg : Bound (dir 1 1) G (i:ℤ)) (hi : i+12 < 512) :
    ∃ v : K, Value (center 0 P) (center 0 (G*Q)) 10 512 (i+12) v ∧
      Value (center (-1) P) (center (-1) (G*Q)) 10 512 (i+12) (-v) := by
  exact h.mothers.split (by decide : 0 < 1) hp hq (i := i) (by simpa using hg) (by omega) hi

theorem Front.compare (h : Front P Q f J) (hp : Level (dir 1 1) P 20)
    (hq : Level (dir 1 1) Q 30) (u : Away P Q U V T g α J a b d e k)
    (hg : Bound (dir 1 1) G (i:ℤ)) (hi : i+12 < 512)
    (he : zoom 1 1 G = x K^m*L)
    (hf : test a b (-1) α (zoom a b T) G = x K^n*W)
    (hj : 1*(i+12)+1*(10-1) = j+(1*15+m))
    (hl : b*(i+12)+a*(10-1) = l+(a*15+n))
    (hm : 1*10+(1*15+m+128) ≤ 1*512) (hn : a*10+(a*15+n+128) ≤ b*512) :
    ∃ v, Moment (inner 10 P) (inner 15 Q) L j v ∧
      Moment (child a b 10 U) (-(child a b 15 V)) W l v := by
  obtain ⟨v,h₁,h₂⟩ := h.split hp hq hg hi
  have hc : Carry (center 0 P) (center 0 Q) P Q 0 0 := by
    rw [center_id]
    intro G m N i v _ hv
    simpa using hv
  have h₃ : test 1 1 0 0 (zoom 1 1 (0 : Plane K)) G = x K^m*L := by
    simpa [test,zoom] using he
  have h₄ := hc.descend h₁ (by decide) (by decide) (by decide) (n := 15)
    h.lowP h.lowQ h₃ hj hm
  have h₅ : Moment (child a b 10 U) (child a b 15 V) W l (-v) :=
    Carry.descend u.carry h₂ (by decide) u.ap u.bp u.hp u.hq hf hl hn
  exact ⟨v,h₄,by simpa using h₅.neg⟩

end J2.Twin
