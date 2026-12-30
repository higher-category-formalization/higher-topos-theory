module

public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter7.GeometricMorphismClasses

import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.HomotopyGroupoids
import all HigherToposTheory.Chapter7.GeometricMorphismClasses
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# The ∞-category of ∞-topoi and étale geometric morphisms

Étale geometric morphisms contain the equivalences and are stable under composition. So they form a
subcategory `RTop^ét` of the ∞-category `RTop` of ∞-topoi and geometric morphisms, with the same
objects. This is the second paragraph of
[HTT Remark 6.3.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635).

A subcategory of an ∞-category `C` is the preimage in `C` of the nerve of a subcategory of the
homotopy category of `C` (HTT §1.2.11). Here `C` is `rTop`, a simplicial subset of the ∞-category of
large ∞-categories, and the subcategory of its homotopy category consists of all objects and of the
classes of the étale geometric morphisms.

## Main statements

* `isIso_homMk_wideHomotopySubcategory_iff`: in the subcategory of an ∞-category given by a class of
  morphisms which contains the isomorphisms of the homotopy category, an edge is an equivalence if
  and only if it is one in the ambient ∞-category.
* `rTopEt`: the ∞-category `RTop^ét`, as a subcomplex of `rTop`. Its inclusion is an inner fibration
  (`innerFibration_rTopEt_ι`), and it is an ∞-category (`quasicategory_rTopEt`).
* `mem_rTopEt_vertex`, `edge_mem_rTopEt_iff`, `mem_rTopEt_iff`: it contains every vertex of `rTop`,
  its edges are the étale geometric morphisms, and a simplex lies in it if and only if its edges do.
  `mem_image_rTopEt_iff` describes it inside the ∞-category of large ∞-categories.
* `edge_mem_rTopEt_of_isIso`: every equivalence of `rTop` lies in `rTopEt`.
  `edge_mem_rTopEt_of_compStruct`: composites of étale morphisms are étale.
* `isIso_homMk_rTopEt_iff`: an edge of `rTopEt` is an equivalence if and only if it is one in
  `rTop`, and if and only if its direct image is a categorical equivalence
  (`isIso_homMk_rTopEt_iff_categoricalEquivalences`).
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Edges and equivalences of a wide subcategory -/

/-- An edge lies in the subcategory of `C` given by a class `W` of morphisms of the homotopy
category if and only if its class lies in `W`. -/
theorem edge_mem_wideHomotopySubcategory_iff {C : SSet.{u}}
    (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative] {x y : C _⦋0⦌} (e : Edge x y) :
    e.edge ∈ (wideHomotopySubcategory C W).obj (op ⦋1⦌) ↔ W (homMk e) := by
  have hcongr {a b a' b' : C _⦋0⦌} (k : Edge a b) (k' : Edge a' b') (hk : k.edge = k'.edge)
      (h : W (homMk k)) : W (homMk k') := by
    obtain ⟨k, rfl, rfl⟩ := k
    obtain ⟨k', rfl, rfl⟩ := k'
    obtain rfl : k = k' := hk
    exact h
  have hid : C.map (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op e.edge = e.edge := by
    rw [op_id, C.map_id]
    rfl
  rw [mem_wideHomotopySubcategory_iff_edges]
  refine ⟨fun h ↦ hcongr (Edge.mk' _) e hid (h (𝟙 _)), fun h α ↦ ?_⟩
  change ⦋1⦌ ⟶ ⦋1⦌ at α
  by_cases hα : α.toOrderHom 0 = α.toOrderHom 1
  · have hfac : α = SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (α.toOrderHom 0) := by
      ext i
      fin_cases i
      · rfl
      · exact congrArg Fin.val hα.symm
    refine hcongr (Edge.id (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (α.toOrderHom 0)).op e.edge))
      (Edge.mk' _) ?_ (by rw [HomotopyCategory.homMk_id]; exact W.id_mem _)
    exact (CategoryTheory.Functor.map_comp_apply C _ _ e.edge).symm.trans
      (congrArg (fun β : ⦋1⦌ ⟶ ⦋1⦌ ↦ C.map β.op e.edge) hfac.symm)
  · have hlt : α.toOrderHom 0 < α.toOrderHom 1 :=
      lt_of_le_of_ne (α.toOrderHom.monotone (by decide)) hα
    have h₀₁ : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
    obtain rfl : α = 𝟙 _ := by
      ext i
      fin_cases i
      · exact congrArg Fin.val (h₀₁ _ _ hlt).1
      · exact congrArg Fin.val (h₀₁ _ _ hlt).2
    exact hcongr e (Edge.mk' _) hid.symm h

/-- **Equivalences in a wide subcategory.** Let `W` be a class of morphisms of the homotopy category
of an ∞-category `C` which is closed under composition and contains all isomorphisms. An edge of the
subcategory of `C` given by `W` is an equivalence if and only if it is an equivalence in `C`. -/
theorem isIso_homMk_wideHomotopySubcategory_iff {C : SSet.{u}} [C.Quasicategory]
    (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative]
    (hW : isomorphisms C.HomotopyCategory ≤ W)
    {x y : (wideHomotopySubcategory C W : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    IsIso (homMk e) ↔ IsIso (homMk (e.map (wideHomotopySubcategory C W).ι)) := by
  constructor
  · intro h
    exact inferInstanceAs
      (IsIso ((mapHomotopyCategory (wideHomotopySubcategory C W).ι).map (homMk e)))
  · intro h
    have hle : equivalenceCore C ≤ wideHomotopySubcategory C W := by
      rw [← wideHomotopySubcategory_isomorphisms_eq_equivalenceCore]
      intro n σ hσ
      rw [mem_wideHomotopySubcategory_iff_edges] at hσ ⊢
      exact fun α ↦ hW _ (hσ α)
    have := equivalenceCore_kanComplex C
    have hmem := (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
      (e.map (wideHomotopySubcategory C W).ι)).2 h
    obtain ⟨e, rfl, rfl⟩ := e
    let e' : Edge _ _ := Edge.mk' (X := (equivalenceCore C : SSet.{u})) ⟨e.1, hmem⟩
    have he' : IsIso (homMk e') := (homotopyCategory_isGroupoid_of_kanComplex
      (X := (equivalenceCore C : SSet.{u}))).all_isIso _
    exact inferInstanceAs (IsIso ((mapHomotopyCategory (Subcomplex.homOfLE hle)).map (homMk e')))

namespace ProperGeometricMorphisms

/-! ### Étale edges of `RTop` -/

/-- A geometric morphism is étale if and only if its direct image, as a bare functor, is. -/
theorem isEtaleRightGeometricMorphism_pushforward_iff {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    IsEtaleRightGeometricMorphism.{u, u + 1} φ.pushforward ↔ φ.IsEtale := by
  refine ⟨?_, fun h ↦ ⟨φ, rfl, h⟩⟩
  rintro ⟨ψ, hψ, h⟩
  have := φ.sourceTopos.quasicategory_ambient
  have := φ.targetTopos.quasicategory_ambient
  exact h.of_areHomotopic (ψ.adjunction.areHomotopic_of_commonRightAdjoint
    (hψ ▸ φ.adjunction))

private theorem isEtaleRightGeometricMorphism_eqToHom_iff {X X' Y Y' : SSet.{u + 1}} (hX : X' = X)
    (hY : Y = Y') (f : X ⟶ Y) :
    IsEtaleRightGeometricMorphism.{u, u + 1} (eqToHom hX ≫ f ≫ eqToHom hY) ↔
      IsEtaleRightGeometricMorphism.{u, u + 1} f := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The direct image functor of a 1-simplex of `RTop`, viewed as an edge between its faces. -/
theorem edgePushforward_mk' (e : (rTop.{u} : SSet.{u + 2}) _⦋1⦌) :
    edgePushforward (Edge.mk' e) = edgeFunctor e.1 := by
  rfl

/-- The morphisms of the homotopy category of `RTop` which are represented by an étale geometric
morphism. By `rTopEtaleHom_homMk_iff` every representative is then étale. -/
@[expose] def rTopEtaleHom : MorphismProperty (rTop.{u} : SSet.{u + 2}).HomotopyCategory :=
  fun x y f ↦ ∃ e : Edge x.as.as y.as.as,
    homMk e = f ∧ IsEtaleRightGeometricMorphism.{u, u + 1} (edgePushforward e)

variable {v w x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}

/-- The class of an edge of `RTop` is étale if and only if its direct image is. -/
theorem rTopEtaleHom_homMk_iff (e : Edge v w) :
    rTopEtaleHom.{u} (homMk e) ↔
      IsEtaleRightGeometricMorphism.{u, u + 1} (edgePushforward e) := by
  refine ⟨?_, fun h ↦ ⟨e, rfl, h⟩⟩
  rintro ⟨e', h, h'⟩
  exact (isEtaleRightGeometricMorphism_iff_of_areHomotopic
    ((homMk_eq_homMk_rTop_iff e' e).1 h)).1 h'

/-- Étale geometric morphisms contain the identities and are stable under composition. -/
instance isMultiplicative_rTopEtaleHom : rTopEtaleHom.{u}.IsMultiplicative where
  id_mem x := by
    induction x using HomotopyCategory.rec with | mk x =>
    rw [← HomotopyCategory.homMk_id, rTopEtaleHom_homMk_iff, edgePushforward_id]
    exact isEtaleRightGeometricMorphism_id (isInfinityTopos_of_mem_rTop x)
  comp_mem {x y z} f g hf hg := by
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    induction z using HomotopyCategory.rec with | mk z =>
    obtain ⟨a, rfl, ha⟩ := hf
    obtain ⟨b, rfl, hb⟩ := hg
    obtain ⟨c, hc⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (homMk a ≫ homMk b)
    refine ⟨c, hc, ?_⟩
    exact (isEtaleRightGeometricMorphism_iff_of_areHomotopic
      ((homMk_comp_homMk_rTop_iff a b c).1 hc.symm)).2 (isEtaleRightGeometricMorphism_comp ha hb)

/-- Every equivalence of `RTop` is étale. -/
theorem isomorphisms_le_rTopEtaleHom :
    isomorphisms (rTop.{u} : SSet.{u + 2}).HomotopyCategory ≤ rTopEtaleHom.{u} := by
  intro x y f hf
  induction x using HomotopyCategory.rec with | mk x =>
  induction y using HomotopyCategory.rec with | mk y =>
  obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = f :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  rw [rTopEtaleHom_homMk_iff]
  obtain ⟨e, rfl, rfl⟩ := e
  exact isEtaleRightGeometricMorphism_of_categoricalEquivalences (isInfinityTopos_of_mem_rTop _)
    (isInfinityTopos_of_mem_rTop _) ((isIso_homMk_rTop_iff e).1 hf)

/-! ### The ∞-category `RTop^ét` -/

/-- **The ∞-category `RTop^ét` of HTT Remark 6.3.5.2**: the subcategory of `RTop` with all objects,
whose morphisms are the étale geometric morphisms. -/
@[expose] noncomputable def rTopEt : (rTop.{u} : SSet.{u + 2}).Subcomplex :=
  wideHomotopySubcategory (rTop.{u} : SSet.{u + 2}) rTopEtaleHom.{u}

/-- **All ∞-topoi are objects of `RTop^ét`.** -/
theorem mem_rTopEt_vertex (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) : v ∈ rTopEt.{u}.obj (op ⦋0⦌) :=
  mem_wideHomotopySubcategory_vertex _ _ v

/-- **Simplices of `RTop^ét`.** A simplex of `RTop` lies in `RTop^ét` if and only if the direct
image of each of its edges is an étale geometric morphism. -/
theorem mem_rTopEt_iff {n : SimplexCategoryᵒᵖ} (σ : (rTop.{u} : SSet.{u + 2}).obj n) :
    σ ∈ rTopEt.{u}.obj n ↔ ∀ α : ⦋1⦌ ⟶ n.unop, IsEtaleRightGeometricMorphism.{u, u + 1}
      (edgeFunctor ((rTop.{u} : SSet.{u + 2}).map α.op σ).1) :=
  (mem_wideHomotopySubcategory_iff_edges _ _ σ).trans
    (forall_congr' fun _ ↦ rTopEtaleHom_homMk_iff _)

/-- **Morphisms of `RTop^ét`.** An edge of `RTop` lies in `RTop^ét` if and only if its direct image
is an étale geometric morphism. -/
theorem edge_mem_rTopEt_iff (e : Edge v w) : e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔
    IsEtaleRightGeometricMorphism.{u, u + 1} (edgePushforward e) :=
  (edge_mem_wideHomotopySubcategory_iff _ e).trans (rTopEtaleHom_homMk_iff e)

/-- An edge of `RTop` given by a geometric morphism `φ` lies in `RTop^ét` if and only if `φ` is
étale. -/
theorem edge_mem_rTopEt_iff_isEtale (e : Edge v w)
    (φ : GeometricMorphism.{u, u + 1} (vertexCarrier v.1) (vertexCarrier w.1))
    (h : φ.pushforward = edgePushforward e) :
    e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔ φ.IsEtale := by
  rw [edge_mem_rTopEt_iff, ← h, isEtaleRightGeometricMorphism_pushforward_iff]

/-- The edge of `RTop` determined by a geometric morphism `p` lies in `RTop^ét` if and only if `p`
is étale. -/
theorem geometricMorphismEdge_mem_rTopEt_iff {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv (geometricMorphismEdge p) ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔ p.IsEtale := by
  obtain ⟨h₁, h₀, h⟩ := edgeFunctor_geometricMorphismEdge p
  have he : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine (edge_mem_rTopEt_iff (Edge.mk' _)).trans ?_
  rw [edgePushforward_mk', ← isEtaleRightGeometricMorphism_pushforward_iff]
  have key (s : (largeCatInfinity.{u}) _⦋1⦌)
      (hs : s = SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι)) :
      IsEtaleRightGeometricMorphism.{u, u + 1} (edgeFunctor s) ↔
        IsEtaleRightGeometricMorphism.{u, u + 1} p.pushforward := by
    subst hs
    rw [h]
    exact isEtaleRightGeometricMorphism_eqToHom_iff _ _ _
  exact key _ he

/-- **`RTop^ét` inside the ∞-category of large ∞-categories.** Its simplices are those whose
vertices are ∞-topoi and whose edges are étale geometric morphisms. -/
theorem mem_image_rTopEt_iff {n : SimplexCategoryᵒᵖ} (σ : (largeCatInfinity.{u}).obj n) :
    σ ∈ (rTopEt.{u}.image rTop.{u}.ι).obj n ↔
      (∀ i : Fin (n.unop.len + 1), IsInfinityTopos.{u, u + 1}
        (vertexCarrier ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))) ∧
      ∀ α : ⦋1⦌ ⟶ n.unop, IsEtaleRightGeometricMorphism.{u, u + 1}
        (edgeFunctor ((largeCatInfinity.{u}).map α.op σ)) := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.2.1, (mem_rTopEt_iff τ).1 hτ⟩
  · rintro ⟨hv, he⟩
    exact ⟨⟨σ, hv, fun α ↦ (he α).isRightGeometricMorphism⟩, (mem_rTopEt_iff _).2 he, rfl⟩

/-- The inclusion of `RTop^ét` in `RTop` is an inner fibration. -/
theorem innerFibration_rTopEt_ι : InnerFibration rTopEt.{u}.ι :=
  innerFibration_homotopySubcategory_ι _ fun _ _ h ↦ WideSubcategory.ext h

/-- **`RTop^ét` is an ∞-category.** -/
instance quasicategory_rTopEt : (rTopEt.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h

/-- **Every equivalence of `RTop` lies in `RTop^ét`.** -/
theorem edge_mem_rTopEt_of_isIso (e : Edge v w) [h : IsIso (homMk e)] :
    e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  (edge_mem_rTopEt_iff e).2 ((rTopEtaleHom_homMk_iff e).1 (isomorphisms_le_rTopEtaleHom _ h))

/-- **Composites of étale geometric morphisms are étale**: in a 2-simplex of `RTop` whose faces
`e : v ⟶ w` and `f : w ⟶ x` lie in `RTop^ét`, the third face lies in `RTop^ét`. -/
theorem edge_mem_rTopEt_of_compStruct {e : Edge v w} {f : Edge w x} {g : Edge v x}
    (t : Edge.CompStruct e f g) (he : e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌))
    (hf : f.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)) : g.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  rw [edge_mem_rTopEt_iff, ← rTopEtaleHom_homMk_iff] at he hf ⊢
  rw [← HomotopyCategory.homMk_comp_homMk t]
  exact rTopEtaleHom.comp_mem _ _ he hf

/-- **Equivalences of `RTop^ét`.** An edge of `RTop^ét` is an equivalence if and only if it is an
equivalence in `RTop`. -/
theorem isIso_homMk_rTopEt_iff {v w : (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ IsIso (homMk (e.map rTopEt.{u}.ι)) :=
  isIso_homMk_wideHomotopySubcategory_iff _ isomorphisms_le_rTopEtaleHom e

/-- An edge of `RTop^ét` is an equivalence if and only if its direct image is an equivalence of
∞-categories. -/
theorem isIso_homMk_rTopEt_iff_categoricalEquivalences
    {v w : (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ categoricalEquivalences (edgePushforward (e.map rTopEt.{u}.ι)) := by
  rw [isIso_homMk_rTopEt_iff]
  obtain ⟨e, rfl, rfl⟩ := e
  exact isIso_homMk_rTop_iff _

end ProperGeometricMorphisms

end HigherToposTheory
