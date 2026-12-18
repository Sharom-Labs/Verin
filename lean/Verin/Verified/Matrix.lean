module
public import Verin.Verified.Division
@[expose] public section
namespace Verin.Verified.Lehmer

/-- The input tails are independently in [0,S). -/
structure Tails (A B S u v : Int) : Prop where
  positive : 0 < S
  first : 0 ≤ u ∧ u < S
  second : 0 ≤ v ∧ v < S
  ordered : 0 < B ∧ B ≤ A

def row (A B a b : Int) := a*A + b*B

def opposite (a b : Int) := (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b)

theorem interpolate {S u v x a b : Int} (sp : 0 < S) (hu : 0 ≤ u ∧ u < S)
    (hv : 0 ≤ v ∧ v < S) (signs : opposite a b) (ea : 0 ≤ x+a) (eb : 0 ≤ x+b) :
    0 ≤ x*S + a*u + b*v := by
  rcases signs with h|h
  · have := Int.mul_nonneg h.1 hu.1
    have := Int.mul_le_mul_of_nonpos_left h.2 hv.2.le
    have := Int.mul_nonneg eb sp.le
    rw [Int.add_mul] at this; omega
  · have := Int.mul_nonneg h.2 hv.1
    have := Int.mul_le_mul_of_nonpos_left h.1 hu.2.le
    have := Int.mul_nonneg ea sp.le
    rw [Int.add_mul] at this; omega

/-- The endpoint pairs `(x+a,y+c)` and `(x+b,y+d)` follow ordinary
    Euclid steps. The alternating signs put the extrema at these two
    corners, so the same quotient works for the full inputs. -/
structure State (A B S u v x y a b c d : Int) : Prop where
  endpoints : 0 ≤ x+a ∧ x+a ≤ 2^63 ∧ 0 ≤ x+b ∧ x+b ≤ 2^63 ∧
              0 ≤ y+c ∧ y+c ≤ 2^63 ∧ 0 ≤ y+d ∧ y+d ≤ 2^63
  ahead : y+c < x+a ∨ y+d < x+b
  signs : (0 ≤ a ∧ b ≤ 0 ∧ c ≤ 0 ∧ 0 ≤ d) ∨ (a ≤ 0 ∧ 0 ≤ b ∧ 0 ≤ c ∧ d ≤ 0)
  det : a*d-b*c = 1 ∨ a*d-b*c = -1
  first : row A B a b = x*S + a*u + b*v
  second : row A B c d = y*S + c*u + d*v
  gcd : Int.gcd (row A B a b) (row A B c d) = Int.gcd A B
  desc : 0 ≤ row A B c d ∧ row A B c d ≤ row A B a b ∧ row A B a b ≤ A ∧
         row A B c d ≤ B ∧ (b ≠ 0 → row A B c d < B)

variable {A B S u v x y a b c d q : Int}

theorem start (h : Tails A B S u v) (small : x < 2^63) (le : 0 ≤ y ∧ y ≤ x)
    (ex : A = x*S+u) (ey : B = y*S+v) : State A B S u v x y 1 0 0 1 := by
  have := h.ordered
  constructor <;> simp [row] <;> omega

theorem quotient_range (nn : 0 ≤ x) (pos : 0 < y) (eq : q = x.tdiv y) :
    0 ≤ x-q*y ∧ x-q*y < y := by
  rw [eq,Int.tdiv_eq_ediv,ite_eq_left (Or.inl nn),Int.add_zero]
  have le := Int.ediv_mul_le x pos.ne'
  have lt : x < y*(x/y)+y := Int.lt_mul_ediv_self_add pos
  rw [Int.mul_comm y] at lt; omega

theorem advance (h : State A B S u v x y a b c d) (tails : Tails A B S u v)
    (pos : 0 < y+c) (pos' : 0 < y+d) (qa : q = (x+a).tdiv (y+c)) (qb : q = (x+b).tdiv (y+d)) :
    State A B S u v y (x-q*y) c d (a-q*c) (b-q*d) := by
  have bounds := h.endpoints
  have ea := quotient_range (by omega) pos qa
  have eb := quotient_range (by omega) pos' qb
  have qp : 0 < q := by
    have nn := Int.tdiv_nonneg (show 0 ≤ x+a by omega) pos.le
    have := h.ahead
    by_contra! bad
    rw [show q = 0 by omega] at ea eb; simp at ea eb; omega
  rw [Int.mul_add] at ea eb
  have signs := h.signs
  have sn : (0 ≤ c ∧ d ≤ 0 ∧ a-q*c ≤ 0 ∧ 0 ≤ b-q*d) ∨
      (c ≤ 0 ∧ 0 ≤ d ∧ 0 ≤ a-q*c ∧ b-q*d ≤ 0) := by
    rcases signs with s|s
    · have := Int.mul_nonneg qp.le s.2.2.2
      have := Int.mul_nonpos_of_nonneg_of_nonpos qp.le s.2.2.1; omega
    · have := Int.mul_nonneg qp.le s.2.2.1
      have := Int.mul_nonpos_of_nonneg_of_nonpos qp.le s.2.2.2; omega
  have eq : row A B (a-q*c) (b-q*d) = row A B a b - q*row A B c d := by unfold row; ring
  have scale : row A B (a-q*c) (b-q*d) = (x-q*y)*S+(a-q*c)*u+(b-q*d)*v := by
    rw [eq,h.first,h.second]; ring
  refine ⟨by omega,by omega,sn,?_,h.second,scale,?_,?_⟩
  · have det := h.det
    rw [show c*(b-q*d)-d*(a-q*c) = -(a*d-b*c) by ring]; omega
  · rw [eq,Int.gcd_sub_mul_right_right,Int.gcd_comm,h.gcd]
  · have nn : 0 ≤ row A B (a-q*c) (b-q*d) := by
      rw [scale]; apply interpolate tails.positive tails.first tails.second (by unfold opposite; omega) <;> omega
    have diff : S ≤ row A B c d - row A B (a-q*c) (b-q*d) := by
      have aux := interpolate (x := y-(x-q*y)-1) (a := c-(a-q*c)) (b := d-(b-q*d))
        tails.positive tails.first tails.second (by unfold opposite; omega) (by omega) (by omega)
      rw [h.second,scale,← sub_nonneg,show y*S+c*u+d*v-((x-q*y)*S+(a-q*c)*u+(b-q*d)*v)-S =
        (y-(x-q*y)-1)*S+(c-(a-q*c))*u+(d-(b-q*d))*v by ring]; exact aux
    have := h.desc; have := tails.positive; omega

end Verin.Verified.Lehmer
