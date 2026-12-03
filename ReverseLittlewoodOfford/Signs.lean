import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Ring.Abs

namespace ReverseLittlewoodOfford

abbrev Signing (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> decide

def total {n : ℕ} (e : Signing n) : ℤ := ∑ i, sign (e i)

def append {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) : Fin (n+1) → α :=
  Fin.snoc (α := fun _ => α) v x

def appendPair {α : Type*} {n : ℕ} (v : Fin n → α) (x y : α) : Fin (n+2) → α :=
  append (append v x) y

theorem sum_signings_append {n : ℕ} (f : Signing (n+1) → ℕ) :
    ∑ e, f e = (∑ e : Signing n, f (append e true)) +
      ∑ e : Signing n, f (append e false) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem total_append {n : ℕ} (e : Signing n) (b : Bool) :
    total (append e b) = total e + sign b := by
  simp [total, Fin.sum_univ_castSucc, append]

end ReverseLittlewoodOfford
