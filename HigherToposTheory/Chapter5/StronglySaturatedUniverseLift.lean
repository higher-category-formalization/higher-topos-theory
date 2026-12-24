module

public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter5.StronglySaturatedPreimages
public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Strongly saturated classes and the universe lift

A class of edges of a quasicategory `X : SSet.{u}` is often tested against functors from `X` to a
quasicategory `E` in a larger universe, that is, against functors out of the lift of `X`. We show
that strong saturation (HTT 5.5.4.5) descends along the lift. Consequently a functor from the lift
of `X` to `E` that preserves small colimits and inverts a class `S` of edges of `X` inverts its
strongly saturated closure.

The only closure condition that needs an argument is the one for pushouts: the coherent square of
an edge of `Fun(Δ¹, X)` is compared with the square of its lift on the two triangles that make up
`Λ[2, 0] ⋆ Δ⁰`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SimplexCategory SSet LeanFormalizations LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
universe u v w
namespace HigherToposTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : SSet.{u}}
private abbrev up : SSet.{u} ⥤ SSet.{max u v} := SSet.uliftFunctor.{v, u}

private def liftArrowFamily (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    (Δ[1] : SSet.{max u v}) ⟶ (ihom (Δ[1] : SSet.{max u v})).obj (up.{u, v}.obj X) :=
  uliftStdMapEquiv.{u, v} ⦋1⦌ _ s ≫ liftedStdExp.{u, v} ⦋1⦌ X

private theorem uncurry_liftArrowFamily
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    uncurry (liftArrowFamily.{u, v} s) =
      ((uliftStdIso.{u, v} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{u, v} ⦋1⦌).inv) ≫
        Functor.LaxMonoidal.μ up.{u, v} _ _ ≫ up.{u, v}.map (uncurry s) := by
  rw [liftArrowFamily, liftedStdExp, ← Category.assoc, uncurry_pre_app, uliftStdMapEquiv_apply,
    Category.assoc, uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    ← Category.assoc, ← tensorHom_def]

private theorem liftProd_ext {T : SSet.{max u v}} {K L : SSet.{u}} {a b : T ⟶ up.{u, v}.obj (K ⊗ L)}
    (h₁ : a ≫ up.{u, v}.map (fst K L) = b ≫ up.{u, v}.map (fst K L))
    (h₂ : a ≫ up.{u, v}.map (snd K L) = b ≫ up.{u, v}.map (snd K L)) : a = b := by
  ext n x
  have h₁' := congrArg ULift.down (ConcreteCategory.congr_hom (congr_app h₁ n) x)
  have h₂' := congrArg ULift.down (ConcreteCategory.congr_hom (congr_app h₂ n) x)
  exact ULift.down_injective (Prod.ext h₁' h₂')

private theorem spanTriangle_square {Y : SSet.{w}}
    (s : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj Y) :
    spanCoconeTriangle SSet.horn₂₀.ι₀₁ ≫ arrowCoherentPushoutSquare s =
        squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ uncurry s ∧
      spanCoconeTriangle SSet.horn₂₀.ι₀₂ ≫ arrowCoherentPushoutSquare s =
        squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ uncurry s := by
  rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq]
  constructor
  · rw [← fiberCofiberSquareShapeIso_first_triangle, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, cospanConeProductIso_triangleZero]
  · rw [← fiberCofiberSquareShapeIso_second_triangle, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, cospanConeProductIso_triangleOne]

private theorem triangle_lift (i : Fin 2) :
    squareTriangle.{max u v} i ≫ (β_ (Δ[1] : SSet.{max u v}) Δ[1]).hom ≫
      ((uliftStdIso.{u, v} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{u, v} ⦋1⦌).inv) ≫
        Functor.LaxMonoidal.μ up.{u, v} _ _ =
      (uliftStdIso.{u, v} ⦋2⦌).inv ≫ up.{u, v}.map
        (squareTriangle.{u} i ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) := by
  apply liftProd_ext
  · simp only [Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst, braiding_hom_fst_assoc,
      ← Functor.map_comp, braiding_hom_fst]
    apply SSet.yonedaEquiv.injective
    rfl
  · simp only [Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd, braiding_hom_snd_assoc,
      ← Functor.map_comp, braiding_hom_snd]
    apply SSet.yonedaEquiv.injective
    rfl

/-- The horn `Λ[2, 0]` in the larger universe. -/
private theorem exists_liftHorn :
    ∃ h : up.{u, v}.obj (Λ[2, 0] : SSet.{u}) ≅ (Λ[2, 0] : SSet.{max u v}),
    up.{u, v}.map SSet.horn₂₀.ι₀₁ ≫ h.hom = (uliftStdIso.{u, v} ⦋1⦌).hom ≫ SSet.horn₂₀.ι₀₁ ∧
      up.{u, v}.map SSet.horn₂₀.ι₀₂ ≫ h.hom = (uliftStdIso.{u, v} ⦋1⦌).hom ≫ SSet.horn₂₀.ι₀₂ := by
  have : PreservesColimitsOfShape WalkingSpan up.{u, v} := by
    unfold up SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have h := up.{u, v}.map_isPushout SSet.horn₂₀.isPushout.{u}
  have h' : IsPushout (stdSimplex.{max u v}.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2))
      ((uliftStdIso.{u, v} ⦋1⦌).inv ≫ up.{u, v}.map SSet.horn₂₀.ι₀₁)
      ((uliftStdIso.{u, v} ⦋1⦌).inv ≫ up.{u, v}.map SSet.horn₂₀.ι₀₂) :=
    h.of_iso (uliftStdIso.{u, v} ⦋0⦌) (uliftStdIso.{u, v} ⦋1⦌) (uliftStdIso.{u, v} ⦋1⦌)
      (Iso.refl _) rfl rfl (by simp) (by simp)
  refine ⟨h'.isoIsPushout _ _ SSet.horn₂₀.isPushout.{max u v}, ?_, ?_⟩
  · rw [← Iso.inv_comp_eq, ← Category.assoc]
    exact h'.inl_isoIsPushout_hom _ _ SSet.horn₂₀.isPushout
  · rw [← Iso.inv_comp_eq, ← Category.assoc]
    exact h'.inr_isoIsPushout_hom _ _ SSet.horn₂₀.isPushout

private theorem uliftStd_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (uliftStdIso.{u, v} ⦋m⦌).inv ≫ up.{u, v}.map (stdSimplex.{u}.map f) ≫
      (uliftStdIso.{u, v} ⦋n⦌).hom = stdSimplex.{max u v}.map f := by
  rw [← Category.assoc, ← uliftStdIso_inv_natural, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem joinInl_map_comp {K K' L L' Z : SSet.{w}} (f : K ⟶ K') (g : L ⟶ L')
    (h : Quasicategories.simplicialJoin K' L' ⟶ Z) :
    Quasicategories.simplicialJoinInl K L ≫
      simplicialJoinBifunctor.map (f ×ₘ g) ≫ h =
        f ≫ Quasicategories.simplicialJoinInl K' L' ≫ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h)
    (Quasicategories.simplicialJoinInl_naturality f g)).trans (Category.assoc _ _ _))

private theorem joinInr_map_comp {K K' L L' Z : SSet.{w}} (f : K ⟶ K') (g : L ⟶ L')
    (h : Quasicategories.simplicialJoin K' L' ⟶ Z) :
    Quasicategories.simplicialJoinInr K L ≫
      simplicialJoinBifunctor.map (f ×ₘ g) ≫ h =
        g ≫ Quasicategories.simplicialJoinInr K' L' ≫ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h)
    (Quasicategories.simplicialJoinInr_naturality f g)).trans (Category.assoc _ _ _))

private theorem joinStd_lift :
    simplicialJoinBifunctor.map ((uliftStdIso.{u, v} ⦋1⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
      IndAmbient.liftCone.{u, v} (Quasicategories.simplicialJoinStdIso.{u} 1 0).hom ≫
        (uliftStdIso.{u, v} ⦋2⦌).hom =
          (Quasicategories.simplicialJoinStdIso.{max u v} 1 0).hom := by
  apply simplicialJoinStd_hom_ext
  · refine ((joinInl_map_comp (uliftStdIso.{u, v} ⦋1⦌).inv
      (𝟙 (Δ[0] : SSet.{max u v})) _).trans ?_).trans
        (Quasicategories.simplicialJoinStdIso_inl 1 0).symm
    refine (congrArg _ ((IndAmbient.liftCone_diagram_assoc.{u, v}
      (Quasicategories.simplicialJoinStdIso.{u} 1 0).hom _).trans
        (congrArg (up.{u, v}.map · ≫ _) (Quasicategories.simplicialJoinStdIso_inl 1 0)))).trans ?_
    exact uliftStd_map _
  · refine ((joinInr_map_comp (uliftStdIso.{u, v} ⦋1⦌).inv
      (𝟙 (Δ[0] : SSet.{max u v})) _).trans ?_).trans
        (Quasicategories.simplicialJoinStdIso_inr 1 0).symm
    refine (Category.id_comp _).trans ((IndAmbient.liftCone_point_assoc.{u, v}
      (Quasicategories.simplicialJoinStdIso.{u} 1 0).hom _).trans
        (congrArg (_ ≫ up.{u, v}.map · ≫ _) (Quasicategories.simplicialJoinStdIso_inr 1 0)))
          |>.trans ?_
    exact uliftStd_map _

private theorem joinPoint_map_comp {K L M : SSet.{w}} (a : K ⟶ L) (b : L ⟶ M) :
    simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
      simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{w})) =
        simplicialJoinBifunctor.map ((a ≫ b) ×ₘ 𝟙 (Δ[0] : SSet.{w})) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

private theorem liftCone_comp_map {K Y Z : SSet.{u}} (q : simplicialRightCone K ⟶ Y) (f : Y ⟶ Z) :
    IndAmbient.liftCone.{u, v} (q ≫ f) = IndAmbient.liftCone.{u, v} q ≫ up.{u, v}.map f := by
  unfold IndAmbient.liftCone
  rw [Functor.map_comp, Category.assoc]

private theorem spanTriangle_liftCone
    (h : up.{u, v}.obj (Λ[2, 0] : SSet.{u}) ≅ (Λ[2, 0] : SSet.{max u v}))
    {l : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]} {l' : (Δ[1] : SSet.{max u v}) ⟶ Λ[2, 0]}
    (hl : up.{u, v}.map l ≫ h.hom = (uliftStdIso.{u, v} ⦋1⦌).hom ≫ l')
    (c : Quasicategories.simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ X) :
    spanCoconeTriangle l' ≫ simplicialJoinBifunctor.map (h.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
      IndAmbient.liftCone.{u, v} c =
        (uliftStdIso.{u, v} ⦋2⦌).inv ≫ up.{u, v}.map (spanCoconeTriangle l ≫ c) := by
  have hl' : l' ≫ h.inv = (uliftStdIso.{u, v} ⦋1⦌).inv ≫ up.{u, v}.map l := by
    rw [Iso.comp_inv_eq, Category.assoc, hl, Iso.inv_hom_id_assoc]
  have hc : simplicialJoinBifunctor.map (l ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c =
      (Quasicategories.simplicialJoinStdIso 1 0).hom ≫ spanCoconeTriangle l ≫ c := by
    change _ = _ ≫ (_ ≫ simplicialJoinBifunctor.map (l ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ c
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  change ((Quasicategories.simplicialJoinStdIso 1 0).inv ≫
    simplicialJoinBifunctor.map (l' ×ₘ 𝟙 (Δ[0] : SSet.{max u v}))) ≫ _ = _
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ IndAmbient.liftCone.{u, v} c)
    ((joinPoint_map_comp _ _).trans ((congrArg (fun t ↦ simplicialJoinBifunctor.map
      (t ×ₘ 𝟙 (Δ[0] : SSet.{max u v}))) hl').trans (joinPoint_map_comp _ _).symm)))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((IndAmbient.liftCone_naturality.{u, v} l c).trans
    ((congrArg _ hc).trans (liftCone_comp_map _ _)))).trans ?_
  rw [← joinStd_lift.{u, v}]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem isColimitDiagram_square_liftArrowFamily [X.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hs : IsColimitDiagram (arrowCoherentPushoutSquare s)) :
    IsColimitDiagram (arrowCoherentPushoutSquare (liftArrowFamily.{u, v} s)) := by
  let : (up.{u, v}.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  obtain ⟨h, h₁, h₂⟩ := exists_liftHorn.{u, v}
  have this (i : Fin 2) : (uliftStdIso.{u, v} ⦋2⦌).inv ≫ up.{u, v}.map (squareTriangle.{u} i ≫
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry s) = squareTriangle.{max u v} i ≫
        (β_ (Δ[1] : SSet.{max u v}) Δ[1]).hom ≫ uncurry (liftArrowFamily.{u, v} s) := by
    rw [uncurry_liftArrowFamily, ← Category.assoc (squareTriangle.{u} i), Functor.map_comp,
      ← Category.assoc, ← triangle_lift]
    simp only [Category.assoc]
  have key : simplicialJoinBifunctor.map (h.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
      IndAmbient.liftCone.{u, v} (arrowCoherentPushoutSquare s) =
        arrowCoherentPushoutSquare (liftArrowFamily.{u, v} s) := by
    apply isPushout_spanCocone.hom_ext
    · rw [spanTriangle_liftCone h h₁, (spanTriangle_square _).1, (spanTriangle_square _).1]
      exact this 0
    · rw [spanTriangle_liftCone h h₂, (spanTriangle_square _).2, (spanTriangle_square _).2]
      exact this 1
  rw [← key]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso h.inv) _).1
    ((IndAmbient.isColimitDiagram_liftCone_iff.{u, v} _).2 hs)

private theorem edge_liftedStdExp (z : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    edgeOfArrowVertex ((liftedStdExp.{u, v} ⦋1⦌ X).app (op ⦋0⦌) (ULift.up z)) =
      uliftStdMapEquiv.{u, v} ⦋1⦌ X (edgeOfArrowVertex z) := by
  obtain ⟨f, rfl⟩ : ∃ f, arrowVertex f = z :=
    ⟨edgeOfArrowVertex z, arrowVertex_edgeOfArrowVertex z⟩
  rw [edgeOfArrowVertex_arrowVertex]
  exact (congrArg edgeOfArrowVertex (liftedStdExp_arrowVertex.{u, v} f)).trans
    (edgeOfArrowVertex_arrowVertex _)

/-- Strong saturation descends along the universe lift: if a class of edges of the lift of `X` to
a larger universe is strongly saturated for `w`-small shapes, then so is the class of the edges
of `X` whose lifts belong to it. -/
theorem LocalEquivalences.IsStronglySaturated.of_uliftFunctor [X.Quasicategory]
    {T : Set ((Δ[1] : SSet.{max u v}) ⟶ (SSet.uliftFunctor.{v, u}).obj X)}
    (hT : LocalEquivalences.IsStronglySaturated.{max u v, w} T) :
    LocalEquivalences.IsStronglySaturated.{u, w} {f | uliftStdMapEquiv.{u, v} ⦋1⦌ X f ∈ T} where
  pushout {s} hs h := by
    have hv (i : Fin 2) :
        edgeOfArrowVertex ((liftArrowFamily.{u, v} s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
          uliftStdMapEquiv.{u, v} ⦋1⦌ X
            (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      rw [← edge_liftedStdExp]
      rfl
    have := hT.pushout (isColimitDiagram_square_liftArrowFamily.{u, v} hs)
    rw [hv, hv] at this
    exact this h
  colimit {K q} hK hq h := by
    let : (up.{u, v}.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
    let : (up.{u, v}.obj ((ihom (Δ[1] : SSet.{u})).obj X)).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let := isIso_liftedStdExp.{u, v} ⦋1⦌ X
    let q' := IndAmbient.liftCone.{u, v} q ≫ liftedStdExp.{u, v} ⦋1⦌ X
    have hq' : IsColimitDiagram q' :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (MorphismProperty.of_isIso SSet.categoricalEquivalences _) _).2
          ((IndAmbient.isColimitDiagram_liftCone_iff.{u, v} q).2 hq)
    have hK' : FunctorToTypes.Small.{w} (up.{u, v}.obj K) := IndAmbient.small_lift K
    have hpt : q'.app (op ⦋0⦌) (simplicialRightConeVertex _) = (liftedStdExp.{u, v} ⦋1⦌ X).app
        (op ⦋0⦌) (ULift.up (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      refine congrArg ((liftedStdExp.{u, v} ⦋1⦌ X).app (op ⦋0⦌)) ?_
      have := congrArg SSet.yonedaEquiv (IndAmbient.liftCone_point.{u, v} q)
      rw [SSet.yonedaEquiv_comp] at this
      exact this
    have := hT.colimit hK' hq' ?_
    · rw [hpt, edge_liftedStdExp] at this
      exact this
    · rintro ⟨x⟩
      have hx : (simplicialRightConeDiagram.app (up.{u, v}.obj K) ≫ q').app (op ⦋0⦌) (ULift.up x) =
          (liftedStdExp.{u, v} ⦋1⦌ X).app (op ⦋0⦌)
            (ULift.up ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :=
        congrArg ((liftedStdExp.{u, v} ⦋1⦌ X).app (op ⦋0⦌))
          (ConcreteCategory.congr_hom (CC := fun T : Type (max u v) ↦ T)
            (NatTrans.congr_app (IndAmbient.liftCone_diagram.{u, v} q) (op ⦋0⦌))
            (ULift.up x : (up.{u, v}.obj K) _⦋0⦌))
      rw [hx, edge_liftedStdExp]
      exact h x
  twoOfThree s := by
    have := hT.twoOfThree (uliftStdMapEquiv.{u, v} ⦋2⦌ X s)
    have hd (i : Fin 3) : stdSimplex.δ i ≫ uliftStdMapEquiv.{u, v} ⦋2⦌ X s =
        uliftStdMapEquiv.{u, v} ⦋1⦌ X (stdSimplex.δ i ≫ s) :=
      (uliftStdMapEquiv_pre.{u, v} (SimplexCategory.δ i) s).symm
    rw [hd, hd, hd] at this
    exact this

/-- A functor out of the lift of `X` that preserves small colimits and inverts the lifts of the
edges in `S` inverts the lifts of all edges in the strongly saturated closure of `S`. -/
theorem LocalEquivalences.isEquivalenceEdge_uliftStdMapEquiv_comp_of_mem_closure [X.Quasicategory]
    {E : SSet.{max u v}} [E.Quasicategory] {F : (SSet.uliftFunctor.{v, u}).obj X ⟶ E}
    (hX : PresheafAmbient.AdmitsSmallColimits.{w, max u v} ((SSet.uliftFunctor.{v, u}).obj X))
    (hE : PresheafAmbient.AdmitsSmallColimits.{w, max u v} E)
    (hF : PresheafAmbient.PreservesSmallColimits.{w, max u v} F) {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : ∀ f ∈ S, IsEquivalenceEdge (uliftStdMapEquiv.{u, v} ⦋1⦌ X f ≫ F))
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : f ∈ stronglySaturatedClosure.{u, w} S) :
    IsEquivalenceEdge (uliftStdMapEquiv.{u, v} ⦋1⦌ X f ≫ F) := by
  let : (up.{u, v}.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  exact (stronglySaturatedClosure_subset_iff
    (isStronglySaturated_equivalenceKernel F @hX @hE @hF).of_uliftFunctor).2 hS hf

end

end HigherToposTheory
