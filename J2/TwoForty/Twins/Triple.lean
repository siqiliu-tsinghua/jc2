module

public import J2.Twin.Triple

/-! # First and second moments at the same triple root -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q U V T G W : Plane K}
    {f : Polynomial K} {z δ J v : K} {i d : ℕ}

/-- Fix a single translation before choosing the polynomial weight. -/
structure Triple (P Q : Plane K) (f : Polynomial K) (J z δ : K) (T : Plane K) : Prop where
  side : Side P Q f J 5 4
  root : f.rootMultiplicity z = 3
  data : ∃ U V, Tie U V 2 3 3 3 2 ∧ Carry (center z P) (center z Q) U V δ T ∧
    EndForm 2 3 3 2 (initialCol U 3 2 6) (initialCol V 3 2 9) (amplitude f 3 z) (2*J)

theorem fix_triple (h : Side P Q f J 5 4) (hz : f.rootMultiplicity z = 3) :
    ∃ δ T, Triple P Q f J z δ T := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨δ,T,ht⟩ := path.carry
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg (d := 1) rfl (by decide) rfl
  exact ⟨δ,T,h,hz,U,V,t,ht,by rw [amplitude_factor hg]; simpa using hf⟩

namespace Triple
variable (h : Triple P Q f J z δ T)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem silent (hd : d ≤ 16) (ht : x K^d ∣ test 3 2 z δ (zoom 3 2 T) G)
    (hi : 2*i < 12+d) : Silent P (G*Q) 2 3 128 i z := by
  obtain ⟨U,V,t,hc,_⟩ := h.data
  intro u hv
  exact hc.early hv (by decide) t.ap t.bp t.first t.second ht (by omega) (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem read_at (hv : Value (center z P) (center z (G*Q)) 6 128 i v)
    (ht : test 3 2 z δ (zoom 3 2 T) G = x K^d*W) (hi : 2*i = 12+d) (hd : d ≤ 16) :
    ∃ A B R : Polynomial K, EndForm 2 3 3 2 A B (amplitude f 3 z) (2*J) ∧
      R.degree < 6 ∧ R.coeff 5 = v*A.coeff 6 ∧ A ∣ border W*B-R := by
  obtain ⟨U,V,t,hc,hf⟩ := h.data
  obtain ⟨R,hr,he,hdiv⟩ := hc.leading hv (by decide) t.ap t.bp t.first t.second
    ht (by omega) (by omega) hf.da
  exact ⟨_,_,_,hf,hr,he,hdiv⟩

omit [IsAlgClosed K] in
theorem local_ne (hv : Value (center z P) (center z (G*Q)) 6 128 i 0)
    (ht : test 3 2 z δ (zoom 3 2 T) G = x K^d*W) (hi : 2*i = 12+d) (hd : d ≤ 16)
    {c : K} (hw : border W = Polynomial.C c) : c = 0 := by
  obtain ⟨A,B,R,hf,hr,he,hdiv⟩ := h.read_at hv ht hi hd
  rw [hw] at hdiv
  by_contra hn
  obtain ⟨g,hg,hz⟩ := order_factor h.side.monic.ne_zero z
  rw [h.root] at hg
  have hu : amplitude f 3 z ≠ 0 := by rw [amplitude_factor hg]; exact hz
  have ht' : A ∣ B-R*Polynomial.C c⁻¹ := by
    convert dvd_mul_of_dvd_left hdiv (Polynomial.C c⁻¹) using 1
    rw [sub_mul,mul_right_comm,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  have hj : 2*J ≠ 0 := by norm_num [h.side.jn]
  have he' := hf.triple hu hj (by rw [Polynomial.degree_mul_C (inv_ne_zero hn)]; exact hr)
    (v := 0) (by rw [Polynomial.coeff_mul_C,he,zero_mul,zero_mul]) ht'
  norm_num [h.side.jn] at he'

theorem focus (hs : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1)
    (hv : Twin.Moment P Q G i v) (hi : i < 10) :
    Value (center z P) (center z (G*Q)) 6 128 i v := by
  refine h.side.focus h.root (by decide) (by decide) hv (by omega) ?_
  intro w hw hn
  have := hs w hw
  rw [show f.rootMultiplicity w = 1 by omega]
  exact h.side.light (by decide) (by omega) (by omega) _ _

theorem coefficient (hv : Twin.Moment P Q G 6 0) : (border G).eval z = 0 := by
  have hh := h.side.focus h.root (by decide) (by decide) hv (by decide) (by
    intro w hw hn
    have := Cover.two_orders h.side.monic.ne_zero hw
    rw [h.side.degree,h.root] at this
    rcases (show f.rootMultiplicity w = 1 ∨ f.rootMultiplicity w = 2 by omega) with he|he
    · rw [he]; exact h.side.light (by decide) (by decide) (by decide) _ _
    · rw [he]; exact h.side.double_delay he (by decide) _)
  exact h.local_ne hh (d := 0) (by rw [pow_zero,one_mul]) rfl (by decide)
    (border_test (by decide) (by decide) _ _ _ _)

end Triple

end J2.TwoForty.Twins
