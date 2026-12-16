module

public import J2.TripleSixteen.Rows

/-! # Reducing the angular equation twice modulo the node polynomial -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Check

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}
variable {σ : ℕ → K} {a e f j r v : Series} {B W : K[X]}
  {qs rs us vs xs : List Check.Sum}

def tone (a e f : Series) := (a.deriv.prod (e.pow 2)).prod (f.pow 5)
def finalRows (j r v : Series) :=
  (((j.pow 2).scalar 3).plus ((j.prod r).scalar 60)).plus (v.scalar 100)

def residueEq (J : K) (B W : K[X]) := 3*C J^2+60*(C J*B)+100*W

theorem tone_spec (ha : ModelsCoeffs σ a A) (he : ModelsCoeffs σ e H)
    (hf : ModelsCoeffs σ f T) : ModelsCoeffs σ (tone a e f) (color A H T) :=
  (ha.deriv.prod (he.pow _)).prod (hf.pow _)

theorem final_spec (hj : ModelsCoeffs σ j (C J)) (hr : ModelsCoeffs σ r B)
    (hv : ModelsCoeffs σ v W) : ModelsCoeffs σ (finalRows j r v) (residueEq J B W) := by
  simpa only [finalRows,residueEq,Int.cast_ofNat,map_ofNat] using
    (((hj.pow 2).scalar 3).plus ((hj.prod hr).scalar 60)).plus (hv.scalar 100)

theorem residue_lt (J : K) (hb : B.natDegree < n) (hw : W.natDegree < n) :
    (residueEq J B W).natDegree < n := by
  refine lt_of_le_of_lt (natDegree_add_le ..) (max_lt
    (lt_of_le_of_lt (natDegree_add_le ..) (max_lt ?_ ?_)) ?_)
  · refine lt_of_le_of_lt natDegree_mul_le ?_
    simp only [natDegree_pow,natDegree_C,natDegree_ofNat]
    omega
  · refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_ofNat,zero_add]
    exact (natDegree_C_mul_le J B).trans_lt hb
  · refine lt_of_le_of_lt natDegree_mul_le ?_
    rwa [natDegree_ofNat,zero_add]

theorem Signed.residue (s : Signed A H T J) (hb : A ∣ color A H T-B)
    (hw : A ∣ B^2-W) (db : B.natDegree < A.natDegree) (dw : W.natDegree < A.natDegree) :
    residueEq J B W = 0 := by
  have h₁ : A ∣ equation J (color A H T) - residueEq J B W := by
    rw [show equation J (color A H T) - residueEq J B W =
      (60*C J+100*(color A H T+B))*(color A H T-B)+100*(B^2-W) by
        rw [equation,residueEq]; ring]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hw _)
  have h₂ := dvd_sub (show A ∣ equation J (color A H T) from s) h₁
  rw [sub_sub_cancel] at h₂
  by_contra hn
  exact (residue_lt J db dw).not_ge (natDegree_le_of_dvd h₂ hn)

theorem color_degree (da : A.natDegree = n) (de : H.natDegree = h) (dt : T.natDegree = t) :
    (color A H T).natDegree ≤ n-1+2*h+5*t := by
  apply natDegree_mul_le.trans
  rw [natDegree_pow,dt]
  apply Nat.add_le_add_right
  apply natDegree_mul_le.trans
  rw [natDegree_pow,de,← da]
  exact Nat.add_le_add_right (natDegree_derivative_le _) _

theorem System.read_angle [CharP K 37] (s : System n h l d A H L D)
    (ht : T.natDegree = t) (hs : Signed A H T J) (hn : 0 < n)
    (ha : ModelsCoeffs σ a A) (he : ModelsCoeffs σ e H)
    (hf : ModelsCoeffs σ f T) (hj : ModelsCoeffs σ j (C J))
    (h₁ : Series.division 37 n (n-1+2*h+5*t) a (tone a e f) qs rs = true)
    (h₂ : Series.division 37 n (2*(n-1)) a ((Series.table rs).pow 2) us vs = true)
    (hl : xs.length ≤ n)
    (h₃ : scan 0 n 1 (finalRows j (.table rs) (.table vs)) xs = true) :
    Zeroes σ xs := by
  obtain ⟨hb,lb⟩ := ha.division (tone_spec ha he hf) s.da.le (color_degree s.da s.dh ht) h₁
  have db := realize_lt σ hn lb
  have hr := ModelsCoeffs.table σ rs
  obtain ⟨hw,lw⟩ := ha.division (hr.pow 2) s.da.le (by rw [natDegree_pow]; omega) h₂
  have dw := realize_lt σ hn lw
  have hz := hs.residue hb hw (db.trans_eq s.da.symm) (dw.trans_eq s.da.symm)
  apply scan_zero (final_spec hj hr (ModelsCoeffs.table σ vs)) h₃ (by simp) hl
  intros
  rw [hz,coeff_zero]

end J2.TripleSixteen
