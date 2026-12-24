module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.ClassifierFiberEquivalences
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Coproducts in `Cat∞ᵒᵖ` are products of ∞-categories

A morphism `y ⟶ z` of `Cat∞ᵒᵖ` is a functor `C_z ⟶ C_y`. Let `q` be a coproduct diagram in
`Cat∞ᵒᵖ`, with values `C_a` and cone point `C`. We prove that the functors `C ⟶ C_a` given by the
legs of `q` form an equivalence of `C` with the simplicial product `∏ C_a`
(`categoricalEquivalences_lift_opEdgeFunctor_leg`).

The legs have the universal property of a product in the homotopy category of `Cat∞`, and so have
the projections of `∏ C_a`, since a homotopy of functors to a product is a family of homotopies.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

open LeftExactInfinityCategories

/-- The ∞-category given by an object of `Cat∞ᵒᵖ`. -/
abbrev opObject (y : catInfinity.{v}.op _⦋0⦌) : SSet.{v} :=
  (catInfinity.vertexEquiv (opObjEquiv y)).1

/-- The functor `C_z ⟶ C_y` given by a morphism `y ⟶ z` of `Cat∞ᵒᵖ`. -/
@[expose] def opEdgeFunctor {y z : catInfinity.{v}.op _⦋0⦌} (c : Edge y z) :
    opObject z ⟶ opObject y :=
  edgeFunctor (edgeOfOpEdge c)

private theorem δ_opObjEquiv_two' {Y : SSet.{v}} (τ : Y.op _⦋2⦌) (i : Fin 3) :
    Y.δ i (opObjEquiv τ) = opObjEquiv (Y.op.δ i.rev τ) := by
  change Y.map (SimplexCategory.δ i).op (opObjEquiv τ) =
    opObjEquiv (Y.op.map (SimplexCategory.δ i.rev).op τ)
  rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op, SimplexCategory.rev_map_δ,
    Fin.rev_rev]

private theorem edgeOfOpEdge_id {Y : SSet.{v}} (z : Y.op _⦋0⦌) :
    edgeOfOpEdge (Edge.id z) = Edge.id (opObjEquiv z) := by
  apply Edge.ext
  change opObjEquiv (Y.op.map (SimplexCategory.σ (0 : Fin 1)).op z) =
    Y.map (SimplexCategory.σ (0 : Fin 1)).op (opObjEquiv z)
  rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op, SimplexCategory.rev_map_σ]
  rfl

/-- Composition in the homotopy category of `Yᵒᵖ` in terms of the one of `Y`. -/
theorem homMk_edgeOfOpEdge_comp_iff {Y : SSet.{v}} [Y.Quasicategory] {x y z : Y.op _⦋0⦌}
    (a : Edge x y) (b : Edge y z) (c : Edge x z) :
    homMk (edgeOfOpEdge b) ≫ homMk (edgeOfOpEdge a) = homMk (edgeOfOpEdge c) ↔
      homMk a ≫ homMk b = homMk c := by
  have : Y.op.Quasicategory := quasicategory_op
  constructor
  · intro h
    obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    have hδ (i : Fin 3) : Y.op.δ i.rev (opObjEquiv.symm s.simplex) =
        opObjEquiv.symm (Y.δ i s.simplex) :=
      opObjEquiv.injective ((δ_opObjEquiv_two' (opObjEquiv.symm s.simplex) i).symm)
    exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (opObjEquiv.symm s.simplex)
      ((hδ 0).trans (congrArg _ s.d₀)) ((hδ 2).trans (congrArg _ s.d₂))
        ((hδ 1).trans (congrArg _ s.d₁)))
  · intro h
    obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    have hδ (i : Fin 3) := δ_opObjEquiv_two' s.simplex i
    exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (opObjEquiv s.simplex)
      ((hδ 2).trans (congrArg _ s.d₀)) ((hδ 0).trans (congrArg _ s.d₂))
        ((hδ 1).trans (congrArg _ s.d₁)))

/-- Two morphisms of `Cat∞ᵒᵖ` are equal in the homotopy category if and only if their functors are
homotopic. -/
theorem homMk_eq_iff_areHomotopic_opEdgeFunctor {y z : catInfinity.{v}.op _⦋0⦌} (c c' : Edge y z) :
    homMk c = homMk c' ↔ AreHomotopic (opEdgeFunctor c) (opEdgeFunctor c') := by
  have : (catInfinity.{v}.op).Quasicategory := quasicategory_op
  refine Iff.trans ?_ (homMk_eq_iff_areHomotopic_edgeFunctor _ _)
  have h := homMk_edgeOfOpEdge_comp_iff c (Edge.id z) c'
  have hid : edgeOfOpEdge (Edge.id z) = Edge.id (opObjEquiv z) := edgeOfOpEdge_id z
  rw [hid, HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.id_comp,
    Category.comp_id] at h
  exact h.symm

/-- The functor of a composite of morphisms of `Cat∞ᵒᵖ`. -/
theorem homMk_comp_eq_iff_areHomotopic_opEdgeFunctor {x y z : catInfinity.{v}.op _⦋0⦌}
    (a : Edge x y) (b : Edge y z) (c : Edge x z) : homMk a ≫ homMk b = homMk c ↔
      AreHomotopic (opEdgeFunctor c) (opEdgeFunctor b ≫ opEdgeFunctor a) := by
  have : (catInfinity.{v}.op).Quasicategory := quasicategory_op
  have key (d : Edge x z) (hd : homMk a ≫ homMk b = homMk d) :
      AreHomotopic (opEdgeFunctor d) (opEdgeFunctor b ≫ opEdgeFunctor a) := by
    obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      ((homMk_edgeOfOpEdge_comp_iff a b d).2 hd)
    exact areHomotopic_edgeFunctor_of_compStruct s
  refine ⟨key c, fun h ↦ ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Edge x z, homMk d = homMk a ≫ homMk b :=
    exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk b)
  rw [← hd]
  exact (homMk_eq_iff_areHomotopic_opEdgeFunctor _ _).2 ((key d hd.symm).trans h.symm)

/-- Every functor is the functor of a morphism of `Cat∞ᵒᵖ`. -/
theorem exists_opEdgeFunctor_eq {y z : catInfinity.{v}.op _⦋0⦌} (f : opObject z ⟶ opObject y) :
    ∃ c : Edge y z, opEdgeFunctor c = f := by
  let x := opObjEquiv z
  let w := opObjEquiv y
  let c₀ := (catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv w)).symm f
  let e : Edge x w := (functorEdge f).ofEq (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  have he : edgeFunctor e = f := by
    have he : SSet.yonedaEquiv.symm e.edge = c₀.val := Equiv.symm_apply_apply _ _
    have hc : edgeToCoherent e = c₀ := Subtype.ext he
    exact (congrArg _ hc).trans (Equiv.apply_symm_apply _ _)
  have hδ (i : Fin 2) : opObjEquiv (catInfinity.{v}.op.δ i.rev (opObjEquiv.symm e.edge)) =
      catInfinity.{v}.δ i e.edge :=
    (δ_opObjEquiv (Y := catInfinity.{v}) (opObjEquiv.symm e.edge) i).symm
  let c : Edge y z := Edge.mk (opObjEquiv.symm e.edge)
    (opObjEquiv.injective ((hδ 0).trans e.tgt_eq)) (opObjEquiv.injective ((hδ 1).trans e.src_eq))
  have hc : edgeOfOpEdge c = e := Edge.ext rfl
  exact ⟨c, (congrArg edgeFunctor hc).trans he⟩

/-- **Coproducts in `Cat∞ᵒᵖ` are products of ∞-categories.** The functors given by the legs of a
coproduct diagram in `Cat∞ᵒᵖ` form an equivalence from the ∞-category at the cone point to the
product of the ∞-categories of the diagram. -/
theorem categoricalEquivalences_lift_opEdgeFunctor_leg {A : Type (v + 1)}
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}.op}
    (hq : IsCoproductDiagram q) {ι : Type v} (σ : ι ≃ A) :
    categoricalEquivalences (Pi.lift fun i ↦
      opEdgeFunctor (colimitConeLeg q (discreteVertex (σ i)))) := by
  have : (catInfinity.{v}.op).Quasicategory := quasicategory_op
  let F (i : ι) : SSet.{v} :=
    opObject ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i)))
  have hF (i : ι) : (F i).Quasicategory := (catInfinity.vertexEquiv _).2
  let E : SSet.{v} := opObject (colimitConeApex q)
  have hE : E.Quasicategory := (catInfinity.vertexEquiv _).2
  let c (i : ι) : E ⟶ F i := opEdgeFunctor (colimitConeLeg q (discreteVertex (σ i)))
  change categoricalEquivalences (Pi.lift c)
  let P : SmallQuasicategory.{v} := ⟨∏ᶜ F, quasicategory_pi_of_factors hF⟩
  have : (∏ᶜ F).Quasicategory := P.2
  let T : catInfinity.{v}.op _⦋0⦌ := opObjEquiv.symm (catInfinity.vertexEquiv.symm P)
  let e : opObject T ≅ ∏ᶜ F := eqToIso (congrArg Subtype.val
    (((congrArg catInfinity.vertexEquiv (Equiv.apply_symm_apply _ _)).trans
      (catInfinity.vertexEquiv.apply_symm_apply P))))
  -- The functor from the product.
  choose p hp using fun i ↦ exists_opEdgeFunctor_eq (y := (colimitConeDiagram q).app (op ⦋0⦌)
    (discreteVertex (σ i))) (z := T) (e.hom ≫ Pi.π F i)
  let φ := Equiv.piCongrLeft (fun a ↦ HomotopyCategory.mk
    ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)) ⟶ HomotopyCategory.mk T) σ
      fun i ↦ homMk (p i)
  have hφ (i : ι) : φ (σ i) = homMk (p i) := Equiv.piCongrLeft_apply_apply _ σ _ i
  obtain ⟨χ, hχ⟩ := hq.exists_leg_comp (T := T) φ
  obtain ⟨f, rfl⟩ : ∃ f : Edge (colimitConeApex q) T, homMk f = χ :=
    exists_edge_of_homotopyCategory_hom χ
  have hf (i : ι) : AreHomotopic (e.hom ≫ Pi.π F i) (opEdgeFunctor f ≫ c i) := by
    rw [← hp i]
    refine (homMk_comp_eq_iff_areHomotopic_opEdgeFunctor _ f (p i)).1 ((hχ (σ i)).trans (hφ i))
  let s : (∏ᶜ F) ⟶ E := e.inv ≫ opEdgeFunctor f
  have hs : AreHomotopic (s ≫ Pi.lift c) (𝟙 _) := by
    refine (areHomotopic_pi_iff hF).2 fun i ↦ ?_
    have h := ((hf i).comp_left e.inv).symm
    rw [Iso.inv_hom_id_assoc] at h
    simpa only [s, Category.assoc, Pi.lift_comp_π, Category.id_comp] using h
  obtain ⟨k, hk⟩ := exists_opEdgeFunctor_eq (y := T) (z := colimitConeApex q) (Pi.lift c ≫ e.inv)
  have hs' : AreHomotopic (Pi.lift c ≫ s) (𝟙 _) := by
    obtain ⟨d, hd⟩ : ∃ d : Edge (colimitConeApex q) (colimitConeApex q),
      homMk d = homMk f ≫ homMk k := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk k)
    have h₁ : homMk d = 𝟙 _ := by
      rw [hd]
      refine hq.hom_ext fun a ↦ ?_
      obtain ⟨i, rfl⟩ := σ.surjective a
      obtain ⟨g, hg⟩ : ∃ g : Edge ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i))) T,
        homMk g = homMk (colimitConeLeg q (discreteVertex (σ i))) ≫ homMk f :=
          exists_edge_of_homotopyCategory_hom
            (homMk (colimitConeLeg q (discreteVertex (σ i))) ≫ homMk f)
      rw [Category.comp_id, ← Category.assoc, ← hg]
      refine (homMk_comp_eq_iff_areHomotopic_opEdgeFunctor g k _).2 (AreHomotopic.symm ?_)
      have hg' := (homMk_comp_eq_iff_areHomotopic_opEdgeFunctor _ _ _).1 hg.symm
      rw [hk]
      refine (hg'.comp_left _).trans ?_
      have h := ((hf i).comp_left (Pi.lift c ≫ e.inv)).symm
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π] using h
    have h₂ := (homMk_comp_eq_iff_areHomotopic_opEdgeFunctor f k d).1 hd.symm
    rw [← HomotopyCategory.homMk_id, homMk_eq_iff_areHomotopic_opEdgeFunctor] at h₁
    have h₃ : opEdgeFunctor (Edge.id (colimitConeApex q)) = 𝟙 _ :=
      (congrArg edgeFunctor (edgeOfOpEdge_id _)).trans (edgeFunctor_id _)
    rw [h₃] at h₁
    have h := h₂.symm.trans h₁
    rw [hk] at h
    simpa only [s, Category.assoc] using h
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs',
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs⟩

end

end HigherToposTheory
