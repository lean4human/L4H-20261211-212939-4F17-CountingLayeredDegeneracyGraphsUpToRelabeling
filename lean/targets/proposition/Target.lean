import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (depth : ℕ) (width : Fin (depth + 1) → ℕ),
      (∀ i, 0 < width i) →
      (∀ i : Fin depth, width i.castSucc < width i.succ) →
      let V := fun i : Fin (depth + 1) => Fin (width i)
      let Relabeling := (i : Fin (depth + 1)) → Equiv.Perm (V i)
      let Graph :=
        (i : Fin depth) → {f : V i.succ → V i.castSucc // Function.Surjective f}
      let sameShape := fun (g h : Graph) =>
        ∃ s : Relabeling, ∀ (i : Fin depth) (x : V i.succ),
          s i.castSucc ((g i).val x) = (h i).val (s i.succ x)
      let orbit := fun (n : ℕ) (p : Equiv.Perm (Fin n)) (x : Fin n) =>
        (Finset.univ : Finset (Fin n)).image (fun k => (p ^ k.val) x)
      let leaders := fun (n : ℕ) (p : Equiv.Perm (Fin n)) =>
        (Finset.univ : Finset (Fin n)).filter (fun x => ∀ y ∈ orbit n p x, x ≤ y)
      let fixedSurjections := fun (a b : ℕ)
          (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) =>
        ((leaders a p).powerset).sum (fun chosen =>
          let allowed := chosen.biUnion (orbit a p)
          (-1 : ℤ) ^ ((leaders a p).card - chosen.card) *
            (leaders b q).prod (fun x =>
              ((allowed.filter (fun y => (p ^ (orbit b q x).card) y = y)).card : ℤ)))
      (Nat.card (Quot sameShape) : ℤ) *
          Finset.univ.prod (fun i : Fin (depth + 1) => (Nat.factorial (width i) : ℤ)) =
        Finset.univ.sum (fun s : Relabeling =>
          Finset.univ.prod (fun i : Fin depth =>
            fixedSurjections (width i.castSucc) (width i.succ) (s i.castSucc) (s i.succ)))
