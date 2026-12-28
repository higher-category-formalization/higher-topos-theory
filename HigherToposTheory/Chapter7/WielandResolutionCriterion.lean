module

public import HigherToposTheory.Chapter7.WielandStageExact
public import HigherToposTheory.Chapter7.WielandTowerCriterion
public import HigherToposTheory.Chapter7.WielandResolutionTower
public import HigherToposTheory.Chapter7.WielandTowerKanStages

/-!
# The obstruction criterion for a tower of mapping path fibers

Use the free resolution of a bounded unstable module with finite grades.
Each attaching map targets the product indexed by the next free cover.
Exactness, the Kan condition and degreewise finiteness at successor stages
are consequences of the pointed identifications over the preceding stages.

The cochain comparisons remain inputs. In particular, the comparison for
a differential must exhibit a loop in the preceding stage. It need not
provide a nullhomotopy in the successor stage.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {F : ℕᵒᵖ ⥤ SSet.{0}} (c : Cone F) {X : SSet.{0}}
    (x : X _⦋0⦌) (y : c.pt _⦋0⦌)

/-- The basepoint at a stage of the given cone. -/
abbrev stagePoint (s : ℕ) := (c.π.app (op s)).app _ y

/-- A pointed map to the strict limit is null when the attaching maps and
loop classes realize the cochain diagram of the free resolution. -/
theorem nullhomotopy_of_resolution_tower (hc : IsLimit c)
    (h₀ : ∀ k, Finite ((F.obj (op 0)).obj k)) (hK : (F.obj (op 0)).KanComplex)
    (M : UnstableModule) (hfin : ∀ k, Finite (M.grade k)) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (t : ℕ)
    (f : ∀ s, F.obj (op s) ⟶ gem (generatorDegree M (s + 1) (s + t)))
    (e : ∀ s, FiberStep (F.map (homOfLE (Nat.le_succ s)).op) (f s)
      (stagePoint c y s) (stagePoint c y (s + 1)) (gemPoint _))
    (α : ∀ s, ((projectiveResolution M).P s).Hom
      (positivePolynomialTensor (single (s + t))) → Stage c x y s)
    (loops : ∀ s, ((projectiveResolution M).P (s + 1)).Hom
      (positivePolynomialTensor (single (s + 1 + t))) →
        PClass x (loopPoint (gemPoint (generatorDegree M (s + 1) (s + t)))))
    (detect : ∀ s, PClass x (gemPoint (generatorDegree M (s + 1) (s + t))) →
      ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + t))))
    (hα₀ : Function.Surjective (α 0))
    (hsurj : ∀ s, Function.Surjective (loops s))
    (hconnect : ∀ s a, α (s + 1) a = (e s).connect x (loops s a))
    (hzero : ∀ s k v, (detect s RelativeMorphism.const.homotopyClass).map k v = 0)
    (hcomp : ∀ s a k v, (detect s (pushClass (f s) (e s).pointed (α s a))).map k v =
      a.map k (((projectiveResolution M).d s).map k v))
    (hz : ∀ a : ((projectiveResolution M).P 0).Hom (positivePolynomialTensor (single (0 + t))),
      (∀ k v, a.map k v = 0) → α 0 a = RelativeMorphism.const.homotopyClass)
    (hd : ∀ s (b : ((projectiveResolution M).P s).Hom
      (positivePolynomialTensor (single (s + 1 + t))))
      (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ k v, b.map k (((projectiveResolution M).d s).map k v) = a.map k v) →
      ∃ l : PClass x (loopPoint (stagePoint c y s)),
        pushClass (loopMap (f s) _ _ (e s).pointed) (loopMap_point (f s) _ _ (e s).pointed) l =
          loops s a)
    (g : X ⟶ c.pt) (hg : g.app _ x = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ g x y hg).Homotopy RelativeMorphism.const) := by
  have finiteStages := finite_resolutionTower M hfin F h₀ (· + 1) (· + t) f (fun s => (e s).iso)
  let : ∀ j, (F.obj j).KanComplex :=
    kan_gemTower F hK (fun s => generatorDegree M (s + 1) (s + t)) f (fun s => (e s).iso)
  have hp (s : ℕ) : (F.map (homOfLE (Nat.le_succ s)).op).app _ (stagePoint c y (s + 1)) =
      stagePoint c y s := congr($(c.w (homOfLE (Nat.le_succ s)).op).app _ y)
  refine nullhomotopy_of_obstruction_diagram c x y hc finiteStages (projectiveResolution M)
    hM t α (fun s a => detect s (pushClass (f s) (e s).pointed a)) hα₀ ?_ ?_ hcomp hz ?_ g hg
  · intro s z h
    let := gem_kanComplex (generatorDegree M (s + 1) (s + t))
    obtain ⟨l, hl⟩ := ((e s).exact_iff x (hp s) z).mp h
    obtain ⟨a, rfl⟩ := hsurj s l
    exact ⟨a, (hconnect s a).trans hl⟩
  · intro s z k a
    let := gem_kanComplex (generatorDegree M (s + 1) (s + t))
    unfold down
    rw [(e s).obstruction x (hp s) z]
    exact hzero s k a
  · intro s b a ha
    obtain ⟨l, hl⟩ := hd s b a ha
    rw [hconnect, ← hl]
    exact (e s).connect_loop x l

end HigherToposTheory.WielandTower
