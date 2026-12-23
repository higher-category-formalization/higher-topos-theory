module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCoreNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve

public section

open CategoryTheory CategoryTheory.Functor Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)

private def totalDegreeCoreInclude (A : Over D) (d : SimplexCategoryᵒᵖ) :
    totalDegreeFactorization (markedCoreDiagram F) x d A ⟶ totalDegreeFactorization F x d A :=
  (totalDegreeOverIso (markedCoreDiagram F) x A d).inv ≫
    (markedBarRelativeCoreInclude A.hom F x d).toCatHom ≫ (totalDegreeOverIso F x A d).hom

private theorem totalDegreeCoreInclude_vertical (A : Over D) {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    totalDegreeCoreInclude F x A d ≫ totalDegreeVerticalMap F x A k =
      totalDegreeVerticalMap (markedCoreDiagram F) x A k ≫ totalDegreeCoreInclude F x A e := by
  let s := (markedBarRelativeCoreInclude A.hom F x d).toCatHom
  let s' := (markedBarRelativeCoreInclude A.hom F x e).toCatHom
  let v := (markedBarRelativeDegreeMap A.hom F x k).toCatHom
  let v' := (markedBarRelativeDegreeMap A.hom (markedCoreDiagram F) x k).toCatHom
  let a := totalDegreeOverIso F x A d
  let a' := totalDegreeOverIso F x A e
  let b := totalDegreeOverIso (markedCoreDiagram F) x A d
  let b' := totalDegreeOverIso (markedCoreDiagram F) x A e
  have h : s ≫ v = v' ≫ s' := Cat.ext (markedBarRelativeCoreInclude_vertical A.hom F x k)
  change (b.inv ≫ s ≫ a.hom) ≫ a.inv ≫ v ≫ a'.hom =
    (b.inv ≫ v' ≫ b'.hom) ≫ b'.inv ≫ s' ≫ a'.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h]

private theorem totalDegreeCoreInclude_relabelAux {A B : SmallSimplicialCategory.{u}}
    (a : A ⟶ D) (b : B ⟶ D) (p : A ⟶ B) (w : p ≫ b = a) (d : SimplexCategoryᵒᵖ) :
    totalDegreeCoreInclude F x (Over.mk a) d ≫
      totalDegreeFactorizationMap F x d (Over.homMk p w : Over.mk a ⟶ Over.mk b) =
    totalDegreeFactorizationMap (markedCoreDiagram F) x d (Over.homMk p w : Over.mk a ⟶ Over.mk b) ≫
      totalDegreeCoreInclude F x (Over.mk b) d := by
  subst a
  let U := Over.mk (p ≫ b)
  let V := Over.mk b
  let q : U ⟶ V := Over.homMk p rfl
  let a := totalDegreeOverIso F x U d
  let a' := totalDegreeOverIso F x V d
  let c := totalDegreeOverIso (markedCoreDiagram F) x U d
  let c' := totalDegreeOverIso (markedCoreDiagram F) x V d
  let s := (markedBarRelativeCoreInclude (p ≫ b) F x d).toCatHom
  let s' := (markedBarRelativeCoreInclude b F x d).toCatHom
  let v := (markedBarRelativeRelabel b F x p d).toCatHom
  let v' := (markedBarRelativeRelabel b (markedCoreDiagram F) x p d).toCatHom
  let f := totalDegreeFactorizationMap F x d q
  let g := totalDegreeFactorizationMap (markedCoreDiagram F) x d q
  have h : a.hom ≫ f = v ≫ a'.hom := totalDegreeOverIso_relabel F x b p d
  have h' : c.hom ≫ g = v' ≫ c'.hom := totalDegreeOverIso_relabel (markedCoreDiagram F) x b p d
  have hw : s ≫ v = v' ≫ s' := Cat.ext (markedBarRelativeCoreInclude_relabel b F x p d)
  change (c.inv ≫ s ≫ a.hom) ≫ f = g ≫ c'.inv ≫ s' ≫ a'.hom
  apply (cancel_epi c.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, h]
  rw [← Category.assoc c.hom g, h', Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hw, Category.assoc]

private theorem totalDegreeCoreInclude_relabel {A B : Over D} (p : A ⟶ B) (d : SimplexCategoryᵒᵖ) :
    totalDegreeCoreInclude F x A d ≫ totalDegreeFactorizationMap F x d p =
    totalDegreeFactorizationMap (markedCoreDiagram F) x d p ≫ totalDegreeCoreInclude F x B d := by
  rcases A with ⟨A, ⟨⟩, a⟩
  rcases B with ⟨B, ⟨⟩, b⟩
  have h : Over.homMk p.left (Over.w p) = p := Over.homMk_eta p _
  exact h ▸ totalDegreeCoreInclude_relabelAux F x a b p.left (Over.w p) d

private def relativeTotalCatCoreInclude (A : Over D) :
    relativeTotalCatRows (markedCoreDiagram F) x A ⟶ relativeTotalCatRows F x A where
  app d := totalDegreeCoreInclude F x A d
  naturality _ _ k := (totalDegreeCoreInclude_vertical F x A k).symm

/-- The original marked coefficient core gives a natural inclusion of
relative factorization nerves, for all label maps and all simplex operators. -/
def relativeTotalNerveCoreInclude :
    relativeTotalNerveDiagram (markedCoreDiagram F) x ⟶ relativeTotalNerveDiagram F x where
  app A := whiskerRight (relativeTotalCatCoreInclude F x A) nerveFunctor.{u, u}
  naturality {A B} p := by
    apply NatTrans.ext
    funext d
    change nerveFunctor.map (totalDegreeFactorizationMap (markedCoreDiagram F) x d p) ≫
      nerveFunctor.map (totalDegreeCoreInclude F x B d) =
        nerveFunctor.map (totalDegreeCoreInclude F x A d) ≫ nerveFunctor.map (totalDegreeFactorizationMap F x d p)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      totalDegreeCoreInclude_relabel]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
