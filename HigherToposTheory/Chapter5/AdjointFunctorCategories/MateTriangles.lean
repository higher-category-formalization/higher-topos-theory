module

public import HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter1.FunctorSimplicialSets
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})

private theorem facesDiagram (n : ℕ) :
    SSet.Subcomplex.MulticoequalizerDiagram (boundary.{u} n)
      (fun j : Fin (n+1) ↦ stdSimplex.face {j}ᶜ)
      (fun j k ↦ stdSimplex.face {j,k}ᶜ) where
  iSup_eq := (boundary_eq_iSup n).symm
  eq_inf j k := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

private theorem glueFaces {X : SSet.{u}} {n : ℕ}
    (f : Fin (n + 3) → ((Δ[n+1] : SSet.{u}) ⟶ X))
    (h : ∀ (j k : Fin (n+3)) (hj : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hj)) ≫ f j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hj)) ≫ f k) :
    ∃ b : (boundary (n+2) : SSet.{u}) ⟶ X, ∀ j, boundary.ι j ≫ b = f j := by
  let d := facesDiagram.{u} (n+2)
  let A := d.isColimit'
  let B : Multicofork (d.multispanIndex.toLinearOrder.map Subcomplex.toSSetFunctor) :=
    Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
      rintro ⟨⟨a, b⟩, hab : a < b⟩
      have ha : stdSimplex.face.{u} ({a,b}ᶜ) ≤ stdSimplex.face {a}ᶜ := by
        exact (d.eq_inf a b).le.trans inf_le_left
      have hb : stdSimplex.face.{u} ({a,b}ᶜ) ≤ stdSimplex.face {b}ᶜ := by
        exact (d.eq_inf a b).le.trans inf_le_right
      change Subcomplex.homOfLE ha ≫ (stdSimplex.faceSingletonComplIso a).inv ≫ f a =
        Subcomplex.homOfLE hb ≫ (stdSimplex.faceSingletonComplIso b).inv ≫ f b
      rw [stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hab,
        stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hab,
        h a b hab])
  refine ⟨A.desc B, fun j ↦ ?_⟩
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv]
  simpa [A, B, d] using! A.fac B (.right j)

private theorem glueVertices {X : SSet.{u}} (f : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ X)) :
    ∃ b : (boundary 1 : SSet.{u}) ⟶ X, ∀ j, boundary.ι j ≫ b = f j := by
  let d := facesDiagram.{u} 1
  let A := d.isColimit'
  let B : Multicofork (d.multispanIndex.toLinearOrder.map Subcomplex.toSSetFunctor) :=
    Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
      rintro ⟨⟨a, b⟩, hab : a < b⟩
      have ha : a = 0 := by
        apply Fin.ext
        change a.val = 0
        omega
      have hb : b = 1 := by
        apply Fin.ext
        change b.val = 1
        omega
      subst a
      subst b
      apply SSet.hom_ext
      intro m
      apply ConcreteCategory.hom_ext
      rintro ⟨x, hx⟩
      change x ∈ (stdSimplex.face ({(0 : Fin 2), 1}ᶜ)).obj m at hx
      have hempty : ({(0 : Fin 2), 1} : Finset (Fin 2))ᶜ = ∅ := by decide
      rw [hempty] at hx
      simp at hx)
  refine ⟨A.desc B, fun j ↦ ?_⟩
  rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv]
  simpa [A, B, d] using! A.fac B (.right j)

private theorem face_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ f ▷ I = f ≫ IntervalCorrespondence.intervalFace Y i := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem whisker_δ (X : SSet.{u}) (i : Fin 2) :
    X ◁ stdSimplex.δ i =
      CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫
        IntervalCorrespondence.intervalFace X i.rev := by
  fin_cases i <;> apply CartesianMonoidalCategory.hom_ext <;>
    simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem curry_face {X Y : SSet.{u}} (e : X ⊗ I ⟶ Y) (i : Fin 2) :
    stdSimplex.δ i ≫ curry e =
      curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫
        IntervalCorrespondence.intervalFace X i.rev ≫ e) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, whisker_δ, Category.assoc]

private theorem existsRelativeEdge {X Y Z : SSet.{u}} (p : Y ⟶ Z)
    (hp : (monomorphisms SSet.{u}).rlp p) (e : X ⊗ I ⟶ Z) (a : Fin 2 → (X ⟶ Y))
    (h : ∀ i, a i ≫ p = IntervalCorrespondence.intervalFace X i ≫ e) :
    ∃ e' : X ⊗ I ⟶ Y, e' ≫ p = e ∧
      ∀ i, IntervalCorrespondence.intervalFace X i ≫ e' = a i := by
  let fst := CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u})
  obtain ⟨b, hb⟩ := glueVertices (fun i ↦ curry (fst ≫ a i.rev))
  let q := (ihom X).map p
  have sq : CommSq b (boundary.{u} 1).ι q (curry e) := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, hb, boundary.ι_ι_assoc, curry_face]
    dsimp only [q, fst]
    rw [← curry_natural_right, Category.assoc, h]⟩
  obtain ⟨L⟩ := ((rlp_monomorphisms_ihom_map X hp _ inferInstance).sq_hasLift sq).exists_lift
  refine ⟨uncurry L.l, ?_, fun i ↦ ?_⟩
  · apply curry_injective
    rw [curry_natural_right, curry_uncurry]
    exact L.fac_right
  · have hv := congrArg (boundary.ι i.rev ≫ ·) L.fac_left
    rw [← Category.assoc, boundary.ι_ι, ← curry_uncurry L.l, curry_face, hb, Fin.rev_rev] at hv
    let sectionMap : X ⟶ X ⊗ (Δ[0] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
    simpa [sectionMap, fst] using congrArg (sectionMap ≫ ·) (curry_injective hv)

private theorem existsRelativeTriangle {X Y Z : SSet.{u}} (p : Y ⟶ Z)
    (hp : (monomorphisms SSet.{u}).rlp p) (T : X ⊗ (Δ[2] : SSet.{u}) ⟶ Z)
    (e : Fin 3 → (X ⊗ I ⟶ Y))
    (h : ∀ i, e i ≫ p = X ◁ stdSimplex.δ i ≫ T)
    (h01 : IntervalCorrespondence.intervalFace X 1 ≫ e 0 =
      IntervalCorrespondence.intervalFace X 1 ≫ e 1)
    (h02 : IntervalCorrespondence.intervalFace X 0 ≫ e 0 =
      IntervalCorrespondence.intervalFace X 1 ≫ e 2)
    (h12 : IntervalCorrespondence.intervalFace X 0 ≫ e 1 =
      IntervalCorrespondence.intervalFace X 0 ≫ e 2) :
    ∃ T' : X ⊗ (Δ[2] : SSet.{u}) ⟶ Y, T' ≫ p = T ∧
      ∀ i, X ◁ stdSimplex.δ i ≫ T' = e i := by
  obtain ⟨b, hb⟩ := glueFaces (n := 0) (fun i ↦ curry (e i)) (by
    intro j k hj
    fin_cases j <;> fin_cases k <;> try contradiction
    · rw [curry_face, curry_face]
      exact congrArg (fun z ↦ curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ z)) h01
    · rw [curry_face, curry_face]
      exact congrArg (fun z ↦ curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ z)) h02
    · rw [curry_face, curry_face]
      exact congrArg (fun z ↦ curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ z)) h12)
  let q := (ihom X).map p
  have sq : CommSq b (boundary.{u} 2).ι q (curry T) := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, hb, boundary.ι_ι_assoc]
    dsimp only [q]
    rw [← curry_natural_right, h, curry_natural_left]⟩
  obtain ⟨L⟩ := ((rlp_monomorphisms_ihom_map X hp _ inferInstance).sq_hasLift sq).exists_lift
  refine ⟨uncurry L.l, ?_, fun i ↦ ?_⟩
  · apply curry_injective
    rw [curry_natural_right, curry_uncurry]
    exact L.fac_right
  · apply curry_injective
    rw [curry_natural_left, curry_uncurry]
    simpa only [← Category.assoc, boundary.ι_ι, hb] using
      congrArg (boundary.ι i ≫ ·) L.fac_left

private theorem whiskered_homotopy₀ {X Y Z : SSet.{u}} {a b : Y ⟶ Z}
    (e : Homotopy a b) (f : X ⟶ Y) :
    IntervalCorrespondence.intervalFace X 0 ≫ (f ▷ I) ≫ e.h = f ≫ a := by
  rw [← Category.assoc, face_whiskerRight, Category.assoc]
  exact congrArg (f ≫ ·) e.h₀

private theorem whiskered_homotopy₁ {X Y Z : SSet.{u}} {a b : Y ⟶ Z}
    (e : Homotopy a b) (f : X ⟶ Y) :
    IntervalCorrespondence.intervalFace X 1 ≫ (f ▷ I) ≫ e.h = f ≫ b := by
  rw [← Category.assoc, face_whiskerRight, Category.assoc]
  exact congrArg (f ≫ ·) e.h₁

private theorem composeTriangle {X Y : SSet.{u}} [Y.Quasicategory]
    (a b : X ⊗ I ⟶ Y)
    (h : IntervalCorrespondence.intervalFace X 1 ≫ a =
       IntervalCorrespondence.intervalFace X 0 ≫ b) :
    ∃ T : X ⊗ (Δ[2] : SSet.{u}) ⟶ Y,
      X ◁ stdSimplex.δ (2 : Fin 3) ≫ T = a ∧ X ◁ stdSimplex.δ (0 : Fin 3) ≫ T = b := by
  let P := horn₂₁.isPushout.{u}
  have hcompat : stdSimplex.δ (0 : Fin 2) ≫ curry a = stdSimplex.δ (1 : Fin 2) ≫ curry b := by
    rw [curry_face, curry_face]
    exact congrArg (fun z ↦ curry (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ z)) h
  let k := P.desc (curry a) (curry b) hcompat
  let hQ := HigherToposTheory.functorSimplicialSet_quasicategory X Y
  have hKat := (quasicategory_iff_categoricalFibrations_terminal_from _).1 hQ
  have sq : CommSq k (horn 2 1).ι (terminal.from ((ihom X).obj Y)) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨L⟩ := ((hKat _ ⟨inferInstance, (innerAnodyneExtensions.horn_ι (by decide) (by decide)).categoricalEquivalence⟩).sq_hasLift sq).exists_lift
  refine ⟨uncurry L.l, ?_, ?_⟩ <;> apply curry_injective <;>
    rw [curry_natural_left, curry_uncurry]
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, L.fac_left]
    exact P.inl_desc _ _ _
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, L.fac_left]
    exact P.inr_desc _ _ _

/-- A prescribed universal unit controls a triangle of actual natural
transformations. Here the mixed unit and the ending right functor can be
specified independently. -/
public theorem existsMateTriangle {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g k : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (γ : AdjunctionUnitTransformation f k) :
    ∃ (β : Homotopy g k) (V : C ⊗ (Δ[2] : SSet.{u}) ⟶ C),
      C ◁ stdSimplex.δ (2 : Fin 3) ≫ V = η.h ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ V = (f ▷ (Δ[1] : SSet.{u})) ≫ β.h ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ V = γ.h := by
  let M := correspondence g
  let G := associatedRightCylinder g
  have hp : IsCartesianFibration M.projection := isCartesianFibration_correspondence g
  let : InnerFibration M.projection := hp.innerFibration
  obtain ⟨F, T, hLast, hLong, _, hFront⟩ :=
    exists_adjunctionCylinderTriangle_of_unitTransformation M hp f g η G
  have hF := (isUnit_iff_cylinderComponent_isCocartesian η F T hFront hLast hLong).1 hη
  obtain ⟨j, hj, _, hjPrism, hjTarget⟩ := M.exists_categoricalCylinderComparison
    (M.isCocartesianFibration_of_associatedLeft ⟨F, hF⟩) F hF
  let A := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp j
  have hi : categoricalEquivalences A.i := categoricalEquivalences.of_postcomp A.i A.p
    (categoricalEquivalence_of_rlp_monomorphisms A.hp) (A.fac.symm ▸ hj)
  let U := LeftExtensionCylinder.prismIn f ≫ A.i
  let S := LeftExtensionCylinder.sourceIn f ≫ A.i
  let E := LeftExtensionCylinder.targetIn f ≫ A.i
  have hU₀ : IntervalCorrespondence.intervalFace C 0 ≫ U = S := by
    rfl
  have hU₁ : IntervalCorrespondence.intervalFace C 1 ≫ U = f ≫ E := by
    change SSet.ι₁ ≫ (LeftExtensionCylinder.prismIn f ≫ A.i) =
      f ≫ LeftExtensionCylinder.targetIn f ≫ A.i
    rw [← Category.assoc, LeftExtensionCylinder.timeOne_prismIn, Category.assoc]
  have hU : U ≫ A.p = F.hom := by
    dsimp only [U]
    rw [Category.assoc, A.fac, hjPrism]
  have hE : E ≫ A.p = M.targetInclusion := by
    dsimp only [E]
    rw [Category.assoc, A.fac, hjTarget]
  have hS : S ≫ A.p = M.sourceInclusion := by
    rw [← hU₀, Category.assoc, hU]
    exact F.atSource
  obtain ⟨H, hH, hHe⟩ := existsRelativeEdge A.p A.hp G.hom
    (Fin.cases (g ≫ S) (fun _ ↦ E)) (by
      intro i
      fin_cases i
      · change (g ≫ S) ≫ A.p = _
        rw [Category.assoc, hS]
        exact G.atSource.symm
      · exact hE.trans G.atTarget.symm)
  have hH₀ : IntervalCorrespondence.intervalFace D 0 ≫ H = g ≫ S := hHe 0
  have hH₁ : IntervalCorrespondence.intervalFace D 1 ≫ H = E := hHe 1
  obtain ⟨T', _, hT'⟩ := existsRelativeTriangle A.p A.hp T
    (![ (f ▷ I) ≫ H, U, η.h ≫ S ]) (by
      intro i
      fin_cases i
      · change ((f ▷ I) ≫ H) ≫ A.p = _
        rw [Category.assoc, hH]
        exact hLast.symm
      · exact hU.trans hLong.symm
      · change (η.h ≫ S) ≫ A.p = _
        rw [Category.assoc, hS]
        exact hFront.symm)
    (by change IntervalCorrespondence.intervalFace C 1 ≫ (f ▷ I) ≫ H =
          IntervalCorrespondence.intervalFace C 1 ≫ U
        rw [← Category.assoc, face_whiskerRight, Category.assoc, hH₁, hU₁])
    (by change IntervalCorrespondence.intervalFace C 0 ≫ (f ▷ I) ≫ H =
          IntervalCorrespondence.intervalFace C 1 ≫ η.h ≫ S
        have hh : IntervalCorrespondence.intervalFace C 1 ≫ η.h = f ≫ g := η.h₁
        rw [← Category.assoc, face_whiskerRight, Category.assoc, hH₀,
          ← Category.assoc (IntervalCorrespondence.intervalFace C 1), hh, Category.assoc])
    (by change IntervalCorrespondence.intervalFace C 0 ≫ U =
          IntervalCorrespondence.intervalFace C 0 ≫ η.h ≫ S
        have hh : IntervalCorrespondence.intervalFace C 0 ≫ η.h = 𝟙 C := η.h₀
        rw [hU₀, ← Category.assoc, hh, Category.id_comp])
  let v := (LeftExtensionCylinder.isPushout f).desc γ.h k (by
    change IntervalCorrespondence.intervalFace C 1 ≫ γ.h = f ≫ k
    exact γ.h₁)
  have hvP : LeftExtensionCylinder.prismIn f ≫ v = γ.h :=
    (LeftExtensionCylinder.isPushout f).inl_desc _ _ _
  have hvT : LeftExtensionCylinder.targetIn f ≫ v = k :=
    (LeftExtensionCylinder.isPushout f).inr_desc _ _ _
  let sq : CommSq v A.i (terminal.from C) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨L⟩ := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
    A.i ⟨A.hi, hi⟩).sq_hasLift sq).exists_lift
  have hlU : U ≫ L.l = γ.h := by dsimp only [U]; rw [Category.assoc, L.fac_left, hvP]
  have hlE : E ≫ L.l = k := by dsimp only [E]; rw [Category.assoc, L.fac_left, hvT]
  have hlS : S ≫ L.l = 𝟙 C := by
    rw [← hU₀, Category.assoc, hlU]
    exact γ.h₀
  let β : Homotopy g k :=
    { h := H ≫ L.l
      h₀ := by
        change IntervalCorrespondence.intervalFace D 0 ≫ H ≫ L.l = g
        rw [← Category.assoc, hH₀, Category.assoc, hlS, Category.comp_id]
      h₁ := by
        change IntervalCorrespondence.intervalFace D 1 ≫ H ≫ L.l = k
        rw [← Category.assoc, hH₁, hlE]
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }
  refine ⟨β, T' ≫ L.l, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hT' 2]
    change (η.h ≫ S) ≫ L.l = η.h
    rw [Category.assoc, hlS, Category.comp_id]
  · rw [← Category.assoc, hT' 0]
    change ((f ▷ I) ≫ H) ≫ L.l = _
    rw [Category.assoc]
  · rw [← Category.assoc, hT' 1]
    exact hlU

private theorem longFace₀ (X : SSet.{u}) :
    IntervalCorrespondence.intervalFace X 0 ≫ X ◁ stdSimplex.δ (1 : Fin 3) =
      IntervalCorrespondence.intervalFace X 0 ≫ X ◁ stdSimplex.δ (2 : Fin 3) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    rfl

private theorem longFace₁ (X : SSet.{u}) :
    IntervalCorrespondence.intervalFace X 1 ≫ X ◁ stdSimplex.δ (1 : Fin 3) =
      IntervalCorrespondence.intervalFace X 1 ≫ X ◁ stdSimplex.δ (0 : Fin 3) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
    rfl

/-- For a prescribed left transformation and two prescribed units, construct
the actual right transformation and two triangles sharing one literal edge. -/
public theorem existsRightMateWithPrescribedUnits {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f₀ f₁ : C ⟶ D} {g₀ g₁ : D ⟶ C}
    (α : Homotopy f₀ f₁) (η₀ : AdjunctionUnitTransformation f₀ g₀)
    (η₁ : AdjunctionUnitTransformation f₁ g₁) (hη₁ : η₁.IsUnit) :
    ∃ (β : Homotopy g₁ g₀) (γ : AdjunctionUnitTransformation f₁ g₀)
      (U V : C ⊗ (Δ[2] : SSet.{u}) ⟶ C),
        C ◁ stdSimplex.δ (2 : Fin 3) ≫ U = η₀.h ∧
        C ◁ stdSimplex.δ (0 : Fin 3) ≫ U = α.h ≫ g₀ ∧
        C ◁ stdSimplex.δ (1 : Fin 3) ≫ U = γ.h ∧
        C ◁ stdSimplex.δ (2 : Fin 3) ≫ V = η₁.h ∧
        C ◁ stdSimplex.δ (0 : Fin 3) ≫ V = (f₁ ▷ (Δ[1] : SSet.{u})) ≫ β.h ∧
        C ◁ stdSimplex.δ (1 : Fin 3) ≫ V = γ.h := by
  have hα₀ : IntervalCorrespondence.intervalFace C 0 ≫ α.h = f₀ := α.h₀
  have hα₁ : IntervalCorrespondence.intervalFace C 1 ≫ α.h = f₁ := α.h₁
  have hη₀₁ : IntervalCorrespondence.intervalFace C 1 ≫ η₀.h = f₀ ≫ g₀ := η₀.h₁
  obtain ⟨U, hU₂, hU₀⟩ := composeTriangle η₀.h (α.h ≫ g₀) (by
    rw [← Category.assoc, hα₀, hη₀₁])
  let γ : AdjunctionUnitTransformation f₁ g₀ :=
    { h := (C ◁ stdSimplex.δ (1 : Fin 3)) ≫ U
      h₀ := by
        change IntervalCorrespondence.intervalFace C 0 ≫ _ = _
        rw [← Category.assoc, longFace₀, Category.assoc, hU₂]
        exact η₀.h₀
      h₁ := by
        change IntervalCorrespondence.intervalFace C 1 ≫ _ = _
        rw [← Category.assoc, longFace₁, Category.assoc, hU₀, ← Category.assoc, hα₁]
        rfl
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }
  obtain ⟨β, V, hV₂, hV₀, hV₁⟩ := existsMateTriangle η₁ hη₁ γ
  exact ⟨β, γ, U, V, hU₂, hU₀, rfl, hV₂, hV₀, hV₁⟩

end

end HigherToposTheory.AdjointFunctorCategories
