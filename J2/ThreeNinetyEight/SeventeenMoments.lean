module

public import J2.CommonRow.InnerMoment
public import J2.MomentOrder.Centered
public import J2.TwoFiftyTwo.Seventeen.Input
public import J2.Seventeen.Physical

/-! # Three vanishing moments at a seventeenfold root inside a common row -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.InnerSeventeen
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V : Plane K} {z J : K} {f : K[X]}

variable {D c a v B : ℕ} {g : K[X]}

def Flat (U V : Plane K) : Prop :=
  ∃ M : ℕ → ℕ → K, Seventeen.Values U V M ∧ M 7 2 = 0 ∧ M 7 1 = 0 ∧ M 8 4 = 0

theorem flat (h : CommonRow.Joined 2 3 D c 33 a v B P Q U V f)
    (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 3) (hc : c*3 ≤ D)
    (hp : (2*D+(v*8+a*(4+B+1))-3*D)*3 < D)
    (hD : D = a*33) (hb : D = a*B+v*6) (hh : v ≤ 3) (ha : a ≤ 2)
    (hB : 18 < B) (hB' : B ≤ 30) (hz : Face 2 3 6 2 B U V g J)
    (hm : Seventeen.Marked B (center z U) (center z V) (g.comp (X+C z)) J) :
    Flat (center z U) (center z V) := by
  have hu : (border U).Monic := by rw [hz.first]; exact hz.monic.pow _
  have hd : (border U).natDegree = 2*B := by rw [hz.first,natDegree_pow,hz.degree]
  have ht (i j : ℕ) (hi : 6 < i) (hi' : i ≤ 8) (hj : j ≤ 4) :
      AtIndex U (y K^j*V) (2*B) 100 i 0 := by
    let k := v*i+a*(j+B+1)
    have hk : k ≤ v*8+a*(4+B+1) := by unfold k; gcongr
    have hv : v*8+a*(4+B+1) ≤ 3*8+2*(4+30+1) := by gcongr
    have hl := Nat.mul_lt_mul_of_pos_left hi h.vp
    have hl' : (j+3*33)*a < k+(2*33-1)*a := by
      unfold k
      nlinarith only [hl,hD,hb]
    have he : v*i+a*(j+3*B) = 1*k+a*(2*B-1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      unfold k
      have ht := Nat.mul_le_mul_left a (show 1 ≤ 2*B by omega)
      rw [mul_one] at ht
      rw [← Nat.add_sub_assoc ht,← show v*i+a*(j+3*B)+a =
        1*(v*i+a*(j+B+1))+a*(2*B) by ring,Nat.add_sub_cancel]
    have hn : a*(2*B)+(a*(j+3*B)+v*100) ≤ 1*1000 := by
      calc
        _ ≤ 2*(2*30)+(2*(4+3*30)+3*100) := by gcongr
        _ ≤ _ := by decide
    have hm := h.moment ho hc (N := 1000) (M := 100) (i := i) (j := j) (k := k)
      (by omega) hl' he (by omega) hn
    obtain ⟨_,_,ht',_,he'⟩ := hm.unramify h.vp (by omega) (by omega) hu hd
    exact ⟨_,_,ht',he'⟩
  have hu' : (border (center z U)).Monic := by rw [hm.first]; exact hm.monic.pow _
  have hd' : (border (center z U)).natDegree = 2*B := by
    rw [hm.first,natDegree_pow,hm.degree]
  obtain ⟨T,R,hr,ht'⟩ := prepared hu' hd' (by omega) (by decide : 0 < 100) (center z V)
  obtain ⟨M,t⟩ := hm.values hr ht'
  have vanish (i j : ℕ) (hi : 6 < i) (hi' : i ≤ 8) (hj : j ≤ 4) : M i j = 0 := by
    obtain ⟨_,_,hw,he⟩ := MomentOrder.centered_test (by omega) (by decide : 0 < 100)
      hu hd (d := j) (fun l hl => ht i l hi hi' (hl.trans hj)) z
    have he' := hw.border_of_degree (by decide) hu' hd' (one_ne_zero (α := K)) (by simp)
    exact ((t i hi' j).unique (hm.value hw he' hi') (by omega)).trans he
  exact ⟨M,t,vanish 7 2 (by decide) (by decide) (by decide),
    vanish 7 1 (by decide) (by decide) (by decide),vanish 8 4 (by decide) (by decide) (by decide)⟩

end J2.ThreeNinetyEight.InnerSeventeen
