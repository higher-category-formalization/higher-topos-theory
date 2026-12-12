module

public import HigherToposTheory.Chapter1.RealizedStandardProducts
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Topology.CompactOpen
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# Products of realizations on locally compact probes

For the geometric enrichment of [HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the weak equivalences are detected by geometric realization (p. 19).
We show that the comparison for any pair of simplicial sets induces bijections
on maps from locally compact spaces. This includes the paths, cubes and
homotopies needed to compare their homotopy groups.

Tensoring by a locally compact space preserves colimits. First use this with
a realized standard simplex to establish a homeomorphism with an arbitrary
second factor. Then use it with the probe to lift the maps one simplex at
a time. No local compactness of either arbitrary realization is needed.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial
open CartesianMonoidalCategory (prodComparison prodComparisonNatTrans fst snd lift)

universe u

namespace HigherToposTheory
noncomputable section

private theorem topTensorRight_isLeftAdjoint (K : TopCat.{u}) [LocallyCompactSpace K] :
    (tensorRight K).IsLeftAdjoint := by
  let e (A B : TopCat.{u}) : ((tensorRight K).obj A ⟶ B) ≃ (A ⟶ TopCat.of C(K, B)) :=
    { toFun f := TopCat.ofHom (ContinuousMap.curry (X := A) (Y := K) f.hom)
      invFun f := TopCat.ofHom (ContinuousMap.uncurry (Y := K) f.hom)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight (F := tensorRight K)
    (G_obj := fun B ↦ TopCat.of C(K, B)) e (fun _ _ _ _ _ ↦ rfl)⟩⟩

private theorem topTensorLeft_isLeftAdjoint (K : TopCat.{u}) [LocallyCompactSpace K] :
    ((curriedTensor TopCat).obj K).IsLeftAdjoint := by
  have := topTensorRight_isLeftAdjoint K
  exact Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight K).symm

/-- With one standard factor the comparison is a homeomorphism in ordinary TopCat. -/
theorem isIso_prodComparison_stdSimplex_left (p : ℕ) (Y : SSet.{u}) :
    IsIso (prodComparison toTop Δ[p] Y) := by
  have : CompactSpace |(Δ[p] : SSet.{u})| := compactSpace_realization _
  have : T2Space (Convexity.StdSimplex ℝ (Fin (p + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have : T2Space |(Δ[p] : SSet.{u})| := ⦋p⦌.toTopHomeo.symm.t2Space
  have := topTensorLeft_isLeftAdjoint (toTop.obj (Δ[p] : SSet.{u}))
  let D := CostructuredArrow.proj uliftYoneda.{u} Y ⋙ uliftYoneda.{u}
  let α := prodComparisonNatTrans toTop (Δ[p] : SSet.{u})
  have (j : CostructuredArrow uliftYoneda.{u} Y) : IsIso ((D.whiskerLeft α).app j) :=
    isIso_prodComparison_stdSimplex p j.left.len
  have := NatIso.isIso_of_isIso_app (D.whiskerLeft α)
  exact Limits.isIso_app_coconePt_of_preservesColimit D α _ (denseAtUliftYoneda Y)

private def comparisonRight (Y : SSet.{u}) :
    tensorRight Y ⋙ toTop ⟶ toTop ⋙ tensorRight (toTop.obj Y) where
  app X := prodComparison toTop X Y
  naturality X X' f := by
    have h := CartesianMonoidalCategory.prodComparison_natural toTop f (𝟙 Y)
    rw [tensorHom_id, toTop.map_id, tensorHom_id] at h
    exact h

variable {X Y : SSet.{u}} {K : TopCat.{u}}

/-- A family of maps depending on the first simplicial set, with fixed second
projection through the given probe. -/
private theorem liftFamily [LocallyCompactSpace K] (g : K ⟶ toTop.obj Y) :
    ∃ a : toTop ⋙ tensorRight K ⟶ tensorRight Y ⋙ toTop,
      ∀ X : SSet.{u}, a.app X ≫ prodComparison toTop X Y = toTop.obj X ◁ g := by
  have := topTensorRight_isLeftAdjoint K
  let L := toTop ⋙ tensorRight K
  let D := uliftYoneda.{u} (C := SimplexCategory)
  let β : L ⟶ toTop ⋙ tensorRight (toTop.obj Y) :=
    Functor.whiskerLeft toTop ((tensoringRight TopCat).map g)
  let α := comparisonRight Y
  have (n : SimplexCategory) : IsIso ((D.whiskerLeft α).app n) :=
    isIso_prodComparison_stdSimplex_left n.len Y
  have := NatIso.isIso_of_isIso_app (D.whiskerLeft α)
  let e := 𝟙 (D ⋙ L)
  let γ := D.whiskerLeft β ≫ inv (D.whiskerLeft α)
  let a := L.descOfIsLeftKanExtension e (tensorRight Y ⋙ toTop) γ
  have h : a ≫ α = β := by
    apply L.hom_ext_of_isLeftKanExtension e
    rw [Functor.whiskerLeft_comp, ← Category.assoc, Functor.descOfIsLeftKanExtension_fac]
    simp [e, γ]
  exact ⟨a, fun X ↦ NatTrans.congr_app h X⟩

/-- Any given point lifts from a product with a standard simplex by varying
only the first factor. -/
private theorem exists_standard_lift (z : |(X ⊗ Y)|) :
    ∃ (p : ℕ) (f : Δ[p] ⟶ X) (w : |(Δ[p] ⊗ Y)|), toTop.map (f ▷ Y) w = z := by
  obtain ⟨p, x, v, rfl⟩ := exists_realizationPoint z
  let f := SSet.yonedaEquiv.symm x.1
  let y : (Δ[p] ⊗ Y) _⦋p⦌ := (stdSimplex.objEquiv.symm (𝟙 _), x.2)
  refine ⟨p, f, realizationPoint y v, ?_⟩
  rw [realizationPoint_naturality]
  have h : (f ▷ Y).app _ y = x := by
    refine Prod.ext ?_ rfl
    change f.app _ (stdSimplex.objEquiv.symm (𝟙 _)) = x.1
    dsimp only [f]
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    simp
  rw [h]

private theorem liftFamily_point (g : K ⟶ toTop.obj Y)
    (a : toTop ⋙ tensorRight K ⟶ tensorRight Y ⋙ toTop)
    (ha : ∀ X : SSet.{u}, a.app X ≫ prodComparison toTop X Y = toTop.obj X ◁ g)
    (k : K) (z : |(X ⊗ Y)|) (hz : toTop.map (snd X Y) z = g k) :
    a.app X (toTop.map (fst X Y) z, k) = z := by
  obtain ⟨p, f, w, rfl⟩ := exists_standard_lift z
  rw [← toTop.map_comp_apply, CartesianMonoidalCategory.whiskerRight_snd] at hz
  have he : a.app Δ[p] (toTop.map (fst Δ[p] Y) w, k) = w := by
    have := isIso_prodComparison_stdSimplex_left p Y
    apply (TopCat.mono_iff_injective (prodComparison toTop Δ[p] Y)).mp inferInstance
    refine (ConcreteCategory.congr_hom (ha Δ[p]) (toTop.map (fst Δ[p] Y) w, k)).trans ?_
    exact Prod.ext rfl hz.symm
  have h := ConcreteCategory.congr_hom (a.naturality f) (toTop.map (fst Δ[p] Y) w, k)
  rw [← toTop.map_comp_apply, CartesianMonoidalCategory.whiskerRight_fst, toTop.map_comp_apply]
  exact h.trans (congrArg (toTop.map (f ▷ Y)) he)

/-- The canonical comparison is a bijection of underlying sets. -/
theorem bijective_prodComparison_toTop (X Y : SSet.{u}) :
    Function.Bijective (prodComparison toTop X Y) := by
  let K := TopCat.of PUnit.{u+1}
  have : LocallyCompactSpace K := inferInstanceAs (LocallyCompactSpace PUnit.{u+1})
  constructor
  · intro z z' h
    let g : K ⟶ toTop.obj Y := TopCat.ofHom (ContinuousMap.const _ (toTop.map (snd X Y) z))
    obtain ⟨a, ha⟩ := liftFamily g
    have e₁ : toTop.map (fst X Y) z = toTop.map (fst X Y) z' := congrArg Prod.fst h
    have e₂ : toTop.map (snd X Y) z' = g PUnit.unit := congrArg Prod.snd h.symm
    exact (liftFamily_point g a ha PUnit.unit z rfl).symm.trans
      (e₁.symm ▸ liftFamily_point g a ha PUnit.unit z' e₂)
  · rintro ⟨x, y⟩
    let g : K ⟶ toTop.obj Y := TopCat.ofHom (ContinuousMap.const _ y)
    obtain ⟨a, ha⟩ := liftFamily g
    exact ⟨a.app X (x, PUnit.unit), ConcreteCategory.congr_hom (ha X) (x, PUnit.unit)⟩

/-- A map into the product of the realizations from a locally compact space
has a unique continuous lift to the realization of the product. -/
theorem bijective_prodComparison_probe (X Y : SSet.{u}) (K : TopCat.{u})
    [LocallyCompactSpace K] :
    Function.Bijective (fun f : K ⟶ toTop.obj (X ⊗ Y) ↦ f ≫ prodComparison toTop X Y) := by
  constructor
  · intro f g h
    exact TopCat.ext fun k ↦ (bijective_prodComparison_toTop X Y).1 (ConcreteCategory.congr_hom h k)
  · intro f
    obtain ⟨a, ha⟩ := liftFamily (f ≫ snd _ _)
    refine ⟨lift (f ≫ fst _ _) (𝟙 K) ≫ a.app X, ?_⟩
    dsimp only
    rw [Category.assoc, ha]
    exact TopCat.ext fun _ ↦ rfl

/-- The underlying equivalence, without a global continuity assertion on its inverse. -/
def realizationProductEquiv (X Y : SSet.{u}) :
    |(X ⊗ Y)| ≃ (|X| × |Y|) :=
  Equiv.ofBijective _ (bijective_prodComparison_toTop X Y)

theorem realizationProductEquiv_apply (z : |(X ⊗ Y)|) :
    realizationProductEquiv X Y z = (toTop.map (fst X Y) z, toTop.map (snd X Y) z) := by
  rfl

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]

/-- Continuity of the inverse on compact Hausdorff probes in universe zero,
as needed for paths and homotopies of cubes. -/
theorem continuous_realizationProductEquiv_symm {f : T → |X|} {g : T → |Y|}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t ↦ (realizationProductEquiv X Y).symm (f t, g t) := by
  let A := TopCat.of (ULift.{u} T)
  have : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (ULift.{u} T))
  let p : A ⟶ toTop.obj X := TopCat.ofHom ⟨fun t ↦ f t.down, hf.comp continuous_uliftDown⟩
  let q : A ⟶ toTop.obj Y := TopCat.ofHom ⟨fun t ↦ g t.down, hg.comp continuous_uliftDown⟩
  obtain ⟨h, he⟩ := (bijective_prodComparison_probe X Y A).2 (lift p q)
  have e (t : T) : h (ULift.up t) = (realizationProductEquiv X Y).symm (f t, g t) := by
    apply (realizationProductEquiv X Y).eq_symm_apply.mpr
    rw [realizationProductEquiv_apply]
    exact ConcreteCategory.congr_hom he (ULift.up t)
  rw [← funext e]
  exact h.hom.continuous.comp continuous_uliftUp

/-- The two realized projections jointly classify compact Hausdorff probes. -/
theorem existsUnique_realizationProduct_probe (f : C(T, |X|)) (g : C(T, |Y|)) :
    ∃! h : C(T, |(X ⊗ Y)|), ∀ t, (toTop.map (fst X Y) (h t), toTop.map (snd X Y) (h t)) =
      (f t, g t) := by
  let e := realizationProductEquiv X Y
  refine ⟨⟨fun t ↦ e.symm (f t, g t),
    continuous_realizationProductEquiv_symm f.continuous g.continuous⟩, ?_, ?_⟩
  · intro t
    rw [← realizationProductEquiv_apply]
    exact e.apply_symm_apply _
  · intro h hh
    exact ContinuousMap.ext fun t ↦ e.eq_symm_apply.mpr
      ((realizationProductEquiv_apply _).trans (hh t))

end
end HigherToposTheory
