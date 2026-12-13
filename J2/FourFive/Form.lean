module

public import J2.Light.Square

/-! # The two polynomial expansions in the common quadratic -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open MvPolynomial Light

variable {K : Type*} [Field K] {P Q : Plane K} {D : Duo K} {u : Polynomial K}

def left (u p q r : Polynomial K) (s : K) : Plane K :=
  sqY u^4+x K^12*along p*sqY u^2+x K^18*along q*sqY u+x K^24*(along r+C s*y K)

def right (u a b c d e : Polynomial K) (l : K) (m : Polynomial K) : Plane K :=
  sqY u^5+x K^6*along a*sqY u^4+x K^12*along b*sqY u^3+x K^18*along c*sqY u^2+
    x K^24*(along d+C l*y K)*sqY u+x K^30*(along e+along m*y K)

theorem left_form (h : Good D 4 P) (hs : Good D 1 (sqY u)) (hl : Low (P-sqY u^4) 6) :
    ∃ (p q r : Polynomial K) (s : K),
      p.natDegree ≤ 2 ∧ q.natDegree ≤ 3 ∧ r.natDegree ≤ 4 ∧ P = left u p q r s := by
  have hm := sqY_monic u
  obtain ⟨p,T,hp,h₁,l₁,e₁⟩ := (h.sub (hs.pow 4)).even hs hm (j := 2) (k := 2)
    rfl hl (by decide)
  obtain ⟨q,U,hq,h₂,l₂,e₂⟩ := h₁.even hs hm (j := 1) (k := 3) rfl l₁ (by decide)
  obtain ⟨r,s,V,hr,_,l₃,e₃⟩ := h₂.fourth hs hm (j := 0) rfl l₂
  rw [vanishes l₃] at e₃
  refine ⟨p,q,r,s,hp,hq,hr,?_⟩
  unfold left
  linear_combination e₁+e₂+e₃

theorem right_form (h : Good D 5 Q) (hs : Good D 1 (sqY u)) (hq : MonicY Q 10) :
    ∃ (a b c d e : Polynomial K) (l : K) (m : Polynomial K),
      a.natDegree ≤ 1 ∧ b.natDegree ≤ 2 ∧ c.natDegree ≤ 3 ∧ d.natDegree ≤ 4 ∧
      e.natDegree ≤ 5 ∧ m.natDegree ≤ 1 ∧ Q = right u a b c d e l m := by
  have hm := sqY_monic u
  obtain ⟨a,T,ha,h₁,l₁,e₁⟩ := (h.sub (hs.pow 5)).even hs hm (j := 4) (k := 1)
    rfl (hq.sub (hm.pow 5)) (by decide)
  obtain ⟨b,U,hb,h₂,l₂,e₂⟩ := h₁.even hs hm (j := 3) (k := 2) rfl l₁ (by decide)
  obtain ⟨c,V,hc,h₃,l₃,e₃⟩ := h₂.even hs hm (j := 2) (k := 3) rfl l₂ (by decide)
  obtain ⟨d,l,W,hd,h₄,l₄,e₄⟩ := h₃.fourth hs hm (j := 1) rfl l₃
  obtain ⟨e,m,Z,he,hm',_,l₅,e₅⟩ := h₄.strip hs hm (j := 0) (k := 5) rfl l₄
  rw [vanishes l₅] at e₅
  refine ⟨a,b,c,d,e,l,m,ha,hb,hc,hd,he,?_,?_⟩
  · rcases hm' with hz|hdeg
    · simp [hz]
    · omega
  unfold right
  linear_combination e₁+e₂+e₃+e₄+e₅

structure Form (K : Type*) [Field K] where
  u : Polynomial K
  p : Polynomial K
  q : Polynomial K
  r : Polynomial K
  s : K
  a : Polynomial K
  b : Polynomial K
  c : Polynomial K
  d : Polynomial K
  e : Polynomial K
  l : K
  m : Polynomial K
  un : u.eval 0 ≠ 0
  ud : u.natDegree ≤ 7
  pd : p.natDegree ≤ 2
  qd : q.natDegree ≤ 3
  rd : r.natDegree ≤ 4
  ad : a.natDegree ≤ 1
  bd : b.natDegree ≤ 2
  cd : c.natDegree ≤ 3
  dd : d.natDegree ≤ 4
  ed : e.natDegree ≤ 5
  md : m.natDegree ≤ 1

def Form.first (F : Form K) := left F.u F.p F.q F.r F.s
def Form.second (F : Form K) := right F.u F.a F.b F.c F.d F.e F.l F.m

theorem form [CharZero K] [IsAlgClosed K] (h : Good D 4 P) (k : Good D 5 Q)
    (hp : MonicY P 8) (hq : MonicY Q 10) (hc : slice P 7 = 0) :
    ∃ F : Form K, P = F.first ∧ Q = F.second := by
  obtain ⟨u,hd,hn,hs,hl⟩ := h.square hp hc
  obtain ⟨p,q,r,s,hp',hq',hr',he⟩ := left_form h hs hl
  obtain ⟨a,b,c,d,e,l,m,ha,hb,hc',hd',he',hm,hg⟩ := right_form k hs hq
  exact ⟨⟨u,p,q,r,s,a,b,c,d,e,l,m,hn,hd,hp',hq',hr',ha,hb,hc',hd',he',hm⟩,he,hg⟩

end J2.FourFive
