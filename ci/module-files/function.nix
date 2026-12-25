{ lib, config, ... }:
{
  c = lib.mkIf (config.a == 1) (config.a + 1);
}
