module

public import J2.Residue.Directional
public import J2.Residue.Mirror

/-! # Finite preparation when the degree drops on the special fibre -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B V : Plane K} {m N : ℕ}

/-- Finite Weierstrass preparation. Only the fibre at zero is assumed monic. -/
theorem prepare (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hm : 0 < m) (hn : 0 < N) :
    ∃ B V Z : Plane K, MonicY B m ∧ border B = border P ∧ border V = 1 ∧
      P = B*V+x K^N*Z := by
  induction N,hn using Nat.le_induction with
  | base =>
    obtain ⟨Z,hz⟩ := x_dvd (P := P-vertical (border P)) (by simp)
    exact ⟨_,1,Z,monic_vertical hp hd,border_vertical _,map_one _,
      by rw [pow_one,mul_one,← hz]; ring⟩
  | succ n hn ih =>
    obtain ⟨B,V,Z,hB,hb,hv,hz⟩ := ih
    obtain ⟨_,ht⟩ := bound_exists Z (axis 1)
    obtain ⟨L,_,hr⟩ := hB.divide hm ht
    let W := V+x K^n*L
    have hw : border W = 1 := by simp [W,hv,show n ≠ 0 by omega]
    obtain ⟨S,hs⟩ := x_dvd (P := 1-W) (by simp [hw])
    refine ⟨_,W,(Z-B*L)*S,hB.add (low_pad hr n) (by omega),
      by simp [hb,show n ≠ 0 by omega],hw,?_⟩
    rw [hz,pow_succ]
    unfold W at *
    linear_combination x K^n*(Z-B*L)*hs

theorem prepare_num (h : MonicY B m) (hv : border V = 1) (hm : 0 < m) (Q : Plane K) (N : ℕ) :
    ∃ R H T : Plane K, Low R m ∧ Q = R*V+H*B+x K^N*T := by
  obtain ⟨S,hs⟩ := x_dvd (P := 1-V) (by simp [hv])
  induction N with
  | zero => exact ⟨0,0,Q,bound_zero _ _,by simp⟩
  | succ n ih =>
    obtain ⟨R,H,T,hr,ht⟩ := ih
    obtain ⟨_,hb⟩ := bound_exists T (axis 1)
    obtain ⟨L,_,hl⟩ := h.divide hm hb
    refine ⟨_,H+x K^n*L,(T-B*L)*S,hr.add (low_pad hl n),?_⟩
    rw [ht,pow_succ]
    linear_combination x K^n*(T-B*L)*hs

theorem prepared (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hm : 0 < m) (hn : 0 < N) (Q : Plane K) :
    ∃ B R, Piece P Q B R m N ∧ border B = border P := by
  obtain ⟨B,V,Z,hb,he,hv,hz⟩ := prepare hp hd hm hn
  obtain ⟨R,H,T,hr,ht⟩ := prepare_num hb hv hm Q N
  exact ⟨B,R,⟨hb,hr,V,H,Z,T,⟨0,1,by simp [hv]⟩,hz,ht⟩,he⟩

end J2.Residue
